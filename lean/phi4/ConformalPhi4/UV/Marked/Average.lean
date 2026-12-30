import ConformalPhi4.UV.Marked.Fixed
import Mathlib.Analysis.Convex.Integral

/-! 先在紧支区间上的一致范数中取闭凸包。这样无需假定
随机分布有逐点值，也无需对检验函数族交换极限。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Set
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {R B : ℝ} {f g : Test} {n : ℕ}

def restrictTest (R : ℝ) (f : Test) : C(↥(Metric.closedBall (0:R3) R),ℝ) :=
  ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩

def sublevel (H : Ready W w e) (O : Orbit P e) (n : ℕ) (R B : ℝ) :=
  restrictTest R '' {p | InBall R p ∧ bareLimit H O n p ≤ B}

lemma convex_sublevel (H : Ready W w e) (O : Orbit P e) (n : ℕ) (R B : ℝ) :
    Convex ℝ (sublevel H O n R B) := by
  rintro _ ⟨p,⟨hp,h₁⟩,rfl⟩ _ ⟨q,⟨hq,h₂⟩,rfl⟩ a b ha hb he
  refine ⟨a • p + b • q,⟨(hp.smul _).add (hq.smul _),?_⟩,rfl⟩
  exact (limit_convex H O n hp.compact hq.compact ha hb he).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans_eq
      (by rw [← add_mul,he,one_mul]))

lemma sublevel_closed (hf : InBall R f) (h : restrictTest R f ∈ closure (sublevel H O n R B)) :
    bareLimit H O n f ≤ B := by
  obtain ⟨_,M,hM⟩ := boundedTest_of_compact hf.compact
  obtain ⟨C,_,hc⟩ := fixed_bound H O n R (M+1)
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := bareLimit H O n f))
    (show Tendsto (fun t : ℝ => (1-t)*B + t*C) (𝓝[>] 0) (𝓝 B) by
      have h₀ : Continuous (fun t : ℝ => (1-t)*B + t*C) := by fun_prop
      simpa using h₀.continuousWithinAt.tendsto (s := Ioi 0) (x := 0)) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  obtain ⟨_,⟨q,⟨hq,hb⟩,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp h t ht.1
  rw [dist_eq_norm] at hd
  let u := f + ((1-t)/t) • (f-q)
  have hp : InBall R u := fun x hx => by simp [u,hf x hx,hq x hx]
  have hu (x : R3) : |u x| ≤ M+1 := by
    have hx : |f x-q x| ≤ t := by
      by_cases h : ‖x‖ ≤ R
      · exact ((restrictTest R f - restrictTest R q).norm_coe_le_norm
          ⟨x,mem_closedBall_zero_iff.mpr h⟩).trans hd.le
      simp only [hf x (lt_of_not_ge h),hq x (lt_of_not_ge h),sub_self,abs_zero]
      exact ht.1.le
    change |f x + (1-t)/t * (f x - q x)| ≤ M+1
    refine (abs_add_le ..).trans (add_le_add (hM.sup x) ?_)
    have ht' := ht.1
    rw [abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.2) ht'.le)]
    exact (mul_le_mul_of_nonneg_left hx (div_nonneg (sub_nonneg.mpr ht.2) ht'.le)).trans
      (by rw [div_mul_cancel₀ _ ht'.ne']; linarith)
  have he : (1-t) • q + t • u = f := by
    have ht' := ht.1
    ext x
    change (1-t)*q x + t*(f x + (1-t)/t * (f x-q x)) = f x
    field_simp
    ring
  have hx := limit_convex H O n hq.compact hp.compact (sub_nonneg.mpr ht.2)
    ht.1.le (sub_add_cancel _ _)
  rw [he] at hx
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc _ hp hu).1) ht.1.le))

theorem average_le (hf : InBall R f) {S : Set R3} (hs : IsCompact S)
    (hv : volume S ≠ 0) (p : R3 → Test)
    (hp : ∀ y ∈ S, InBall R (p y) ∧ bareLimit H O n (p y) ≤ B)
    (hc : Continuous fun z : R3 × R3 => p z.1 z.2)
    (he : ∀ x, (∫ y in S, p y x) = volume.real S * f x) :
    bareLimit H O n f ≤ B := by
  let K := Metric.closedBall (0:R3) R
  let F : C(R3 × ↥K,ℝ) := ⟨fun z => p z.1 z.2, hc.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hi : IntegrableOn F.curry S := F.curry.continuous.continuousOn.integrableOn_compact hs
  have hm : ∀ᵐ y ∂volume.restrict S, F.curry y ∈ sublevel H O n R B := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    exact ⟨p y,hp y hy,rfl⟩
  have H₀ := (convex_sublevel H O n R B).set_average_mem_closure hv hs.measure_lt_top.ne hm hi
  have heq : (⨍ y in S, F.curry y) = restrictTest R f := by
    rw [setAverage_eq]
    ext x
    rw [ContinuousMap.smul_apply,ContinuousMap.integral_apply hi]
    change (volume.real S)⁻¹ * (∫ y in S, p y x) = f x
    rw [he,inv_mul_cancel_left₀ (show volume.real S ≠ 0 from (ENNReal.toReal_pos hv hs.measure_lt_top.ne).ne')]
  rw [heq] at H₀
  exact sublevel_closed hf H₀

end
end ConformalPhi4.Flow.FC.UV.Marked
