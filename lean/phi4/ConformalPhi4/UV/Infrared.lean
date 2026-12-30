import ConformalPhi4.UV.Iterated

/-! §10.4。将定理 F 的弱极限在紧支检验函数上的特征泛函，
与引理 9.3 输出的任意一对插入常数直接相等。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss Smear CutMeas
noncomputable section
set_option maxHeartbeats 1800000

variable {s : SD} {v : VB s} {η : ℝ} {mw : ℕ} {f : E3 → ℝ} {R : ℕ}

/-- 由余弦和正弦两项读出特征泛函。 -/
def read (x y : ℝ) : ℂ := ((2*x - 1 : ℝ) : ℂ) + ((2*y - 1 : ℝ) : ℂ) * Complex.I

def Insert (I : InsD v) (f : E3 → ℝ) (R : ℕ) (c z C : ℝ) :=
  ∀ (g : Gm s) (w : V0d v g), InsP w.vb (Oc f c) (Bxk R) z C I.θ

theorem insert_limit (h : HΔ s) (S : SM v) (M : SMw v η mw) (hN : 2 ≤ s.N)
    (I : InsD v) (T : Tst f R) {c z C : ℝ} (hi : Insert I f R c z C)
    {cM cu : ℝ} (hcu : 0 ≤ cu) (g : ℕ → Gm s) (w : ∀ n, V0d v (g n))
    (hB : ∀ n, GmB (g n) (w n) cM cu)
    (hJ : ∀ n, ((g n).ρ₀ : ℝ) ^ (0.76 : ℝ) < (s.L : ℝ) ^ ((g n).J + 1))
    (hρ : Tendsto (fun n => ((g n).ρ₀ : ℝ)) atTop atTop) :
    Tendsto (fun n => ∫ φ, Oc f c φ ∂(Md.gib (w n).vb)) atTop (𝓝 z) := by
  obtain ⟨K,hK,hU⟩ := fam_Un h S M hN cM hcu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X,hX⟩ := Md.theorem_F (hK.trans (le_max_left K z)) (C := C)
    I.si.θ_pos.le I.si.θ_lt R (half_pos hε)
  obtain ⟨N,hN'⟩ := eventually_atTop.1 ((hρ.eventually_ge_atTop X).and (hρ.eventually_ge_atTop 0))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨hx,h₀⟩ := hN' n hn
  obtain ⟨hk,hk'⟩ := hU (g n) (w n) (hB n)
  rw [Md.gib_EP _ (T.Oc_meas c) (Oc0 c), Real.dist_eq]
  refine lt_of_le_of_lt (hX (g n).md (w n).vb η mw _ (hk.mono (le_max_left _ _) h₀)
    (hk'.trans (le_max_left _ _)) hx (hJ n) (Oc f c) (Bxk R) z 0 (T.Oc_meas c)
    (Oc0 c) (Oc1 c) (hi _ _) (le_max_right _ _)
    (mem_Bxk.2 ⟨rfl, fun k => by simp⟩)
    (fun x hx => ⟨(mem_Bxk.1 hx).1,fun i => by simpa using (mem_Bxk.1 hx).2 i⟩)
    (fun i => ?_)) (half_lt_self hε)
  change 16 * |(0 : ℤ)| ≤ (g n).ρ₀
  rw [abs_zero,mul_zero]
  exact_mod_cast h₀

theorem read_identity (T : Tst f R) (μ : Measure Sm) [IsProbabilityMeasure μ] :
    (∫ φ, Complex.exp (Complex.I * (ell f φ : ℂ)) ∂μ) =
      read (∫ φ, Oc f 0 φ ∂μ) (∫ φ, Oc f (-(Real.pi / 2)) φ ∂μ) := by
  unfold read
  have hi (c : ℝ) : Integrable (Oc f c) μ := Integrable.of_bound
    (T.Oc_meas c).aestronglyMeasurable 1 (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Oc0 c φ)]; exact Oc1 c φ)
  have hr (c : ℝ) : 2 * (∫ φ, Oc f c φ ∂μ) - 1 = ∫ φ, Real.cos (ell f φ + c) ∂μ := by
    rw [← integral_const_mul,show (1:ℝ) = ∫ _φ : Sm, (1:ℝ) ∂μ by simp,
      ← integral_sub ((hi c).const_mul 2) (integrable_const _)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [Oc]; ring
  have hm (c : ℝ) : Integrable (fun φ => ((Real.cos (ell f φ + c) : ℝ) : ℂ)) μ :=
    (Integrable.of_bound ((Real.measurable_cos.comp (T.meas.add_const c)).aestronglyMeasurable)
      1 (ae_of_all _ fun φ => Real.abs_cos_le_one _)).ofReal
  rw [hr,hr,← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const,
    ← integral_add (hm 0) ((hm _).mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [add_zero]
  rw [← sub_eq_add_neg,Real.cos_sub_pi_div_two,mul_comm,Complex.exp_mul_I]
  push_cast; rfl

def char (π : Law) (p : 𝓢(R3,ℝ)) := ∫ φ : Field R3, Complex.exp (φ p * Complex.I) ∂π

variable {ρ : Mollifier R3} {ℓ a g m : ℝ} {ha : 0 < a} {π : Law}

theorem IR.char_eq (hπ : IR s.D.Δ ρ g m ha π)
    (h : HΔ s) (S : SM v) (M : SMw v η mw) (hN : 2 ≤ s.N) (I : InsD v)
    (hm : RhoOf s.D ρ ℓ) (hℓ : 0 < ℓ) (hn : s.D.Nrm)
    (Ba : Bare v ρ ℓ ha (a ^ (-(3-4*s.D.Δ)) * g) (a ^ (-(3-2*s.D.Δ)) * m))
    (p : 𝓢(R3,ℝ)) (T : Tst (fU s.D.Δ (a*ℓ) p) R)
    {x y C D : ℝ} (hx : Insert I (fU s.D.Δ (a*ℓ) p) R 0 x C)
    (hy : Insert I (fU s.D.Δ (a*ℓ) p) R (-(Real.pi/2)) y D) :
    char π p = read x y := by
  obtain ⟨δ,DD,Mx,H⟩ := prof_of irCutoff
  obtain ⟨cM,cu,β₀,c₁,hcu,hβ₀,hc₁,hreg⟩ := ex_region H v
  have ht : 0 < a*ℓ := mul_pos ha hℓ
  let b (n : ℕ) := ((n:ℝ)+β₀) * (a*ℓ)
  have hb (n) : 0 < b n := mul_pos (by positivity) ht
  have hbt : Tendsto b atTop atTop :=
    (tendsto_atTop_add_const_right _ β₀ tendsto_natCast_atTop_atTop).atTop_mul_const ht
  obtain ⟨⟨ν,hν⟩,hl⟩ := hπ.2 irCutoff b hb hbt
  refine tendsto_nhds_unique (weak_char (fun n => (hν n).prob) hπ.1 (hl ν hν) p) ?_
  have hβ (n) : β₀ ≤ b n / (a*ℓ) := by
    unfold b; rw [mul_div_cancel_right₀ _ ht.ne']
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  choose G w hB hJ hr hD hv using fun n => hreg _ (hβ n)
  have ht' : Tendsto (fun n => ((G n).ρ₀:ℝ)) atTop atTop :=
    tendsto_atTop_mono hr ((hbt.atTop_div_const ht).const_mul_atTop hc₁)
  have h₁ := insert_limit h S M hN I T hx hcu G w hB hJ ht'
  have h₂ := insert_limit h S M hN I T hy hcu G w hB hJ ht'
  have hc : Continuous (Function.uncurry read) := by unfold Function.uncurry read; fun_prop
  refine ((hc.tendsto (x,y)).comp (h₁.prodMk_nhds h₂)).congr' ?_
  filter_upwards [ht'.eventually_ge_atTop (R:ℝ)] with n hnR
  obtain ⟨μ,Tm',hμ,_,hTm,_,he⟩ := hν n
  have he' : Tm' = Tm ρ ha := funext fun φ => ContinuousLinearMap.ext fun f =>
    (hTm φ f).trans (Tm_apply ρ ha φ f).symm
  have hM : ((G n).ρ₀ : ℝ) ≤ (G n).M := by exact_mod_cast (G n).hM
  simp only [Function.comp_apply,Function.uncurry_apply_pair]
  rw [he,he',cut_char ha hm hℓ h.rad hn Ba H (hb n) hμ (hB n).hR (hD n)
    (hv n) T (hnR.trans hM)]
  exact (read_identity T _).symm

end
end ConformalPhi4.Flow.FC.UV
