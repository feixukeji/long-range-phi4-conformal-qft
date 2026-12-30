import ConformalPhi4.UV.Marked.Common

open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}
variable {n j r s d : ℕ} {u v : ℕ → Sm}

def six (M : ℝ) (φ : Sm) := ∀ a ∈ mi 6, ∀ z, |(pa a φ:E3 → ℝ) z| ≤ M

def Samples (u v : ℕ → Sm) := ∃ B ≥ (0:ℝ), (∀ n, six B (u n) ∧ six B (v n)) ∧
  ∀ δ > (0:ℝ), ∃ φ, six B φ ∧ ∀ᶠ n in atTop, six δ (u n-φ) ∧ six δ (v n-φ)

lemma six.val {φ : Sm} (h : six M φ) (z : E3) : |(φ:E3 → ℝ) z| ≤ M := by
  simpa only [pa_zero] using h 0 (mem_mi.mpr (by simp)) z

lemma Samples.zero : Samples (fun _ => 0) (fun _ => 0) :=
  ⟨0,le_rfl,by simp [six],fun _ hd => ⟨0,by simp [six],by simp [six,hd.le]⟩⟩

lemma Pair.samples (h : Pair O A g μ) (H : Ready W w e) (hf : BoundedTest R M f) :
    Samples (fun k => physicalShift H O k k f) (fun k => Limit.offset A k f) := by
  obtain ⟨J,hj,_⟩ := h.shell
  obtain ⟨C,hC,hc⟩ := bands_integral hj h.smooth
  have hm := hf.2.1
  have hu := D.massD_nonneg []
  have hb (n) : six (C*M+D.massD []*M) (Limit.offset A n f) := by
    intro a ha x
    have ht := hf.2.2 a ha
    simp_rw [pa_wd] at ht
    rw [pa_wd]
    exact (H_bound D (dim_lower A) P.L1.le (dim_upper A) n _ hm ht x).trans
      (le_add_of_nonneg_left (by positivity))
  refine ⟨_,by show 0 ≤ C*M+D.massD []*M; positivity,
    fun n => ⟨fun _ ha => initial_bound H (D := D) (fun i => (hc i).2) hC hf n ha,hb n⟩,
    fun δ hd => ?_⟩
  have he : 2*scalingDimension e-3 < 0 := by linarith [dim_upper A]
  have ht := ((tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_pow_atTop_atTop_of_one_lt P.L1)).const_mul (D.massD [])
  have ht' := ht.mul_const M
  rw [mul_zero,zero_mul] at ht'
  simp only [Function.comp_def,neg_neg] at ht'
  obtain ⟨d,hd'⟩ := (ht'.eventually_le_const (half_pos hd)).exists
  refine ⟨_,hb d,?_⟩
  have hs : ∀ᶠ n in atTop, ∀ a ∈ mi 6, ∀ x,
      |(pa a (physicalShift H O n n f - Limit.offset A n f):E3 → ℝ) x| ≤ δ/2 := by
    rw [eventually_all_finset]
    intro a _
    simp_rw [pa_wd]
    filter_upwards [shifted_limit H hj h.smooth hf.compact (wd a) (half_pos hd)] with n hn x
    specialize hn 0 x
    rw [reference_zero,Nat.add_zero] at hn
    exact hn
  filter_upwards [eventually_ge_atTop d,hs] with n hn hn'
  have ht₁ : six (δ/2) (Limit.offset A n f-Limit.offset A d f) := by
    intro a ha x
    have ht₀ := hf.2.2 a ha
    simp_rw [pa_wd] at ht₀
    rw [pa_wd]
    exact (H_tail D (dim_lower A) P.L1.le (dim_upper A) hn _ hm ht₀ x).trans hd'
  refine ⟨fun a ha x => ?_,fun a ha x => (ht₁ a ha x).trans (half_le_self hd.le)⟩
  rw [← sub_add_sub_cancel _ (Limit.offset A n f),map_add]
  exact (abs_add_le ..).trans ((add_le_add (hn' a ha x) (ht₁ a ha x)).trans_eq (add_halves _))

lemma six.reg {φ : Sm} (h : six M φ) (P : Plan N) (X : Finset Blk) :
    largeReg P.κ (restrictSmooth 6 (by decide) X φ) ≤
      Real.exp (X.card * (P.κ * ((mi 6).card * M^2))) := by
  rw [largeReg_restrictSmooth,← Real.exp_sum,Real.exp_le_exp,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ P.κp.le
  refine le_trans (b := ∑ _a ∈ (mi 6).filter (· ≠ 0), M^2) ?_ ?_
  · refine sum_le_sum fun a ha => ?_
    have hi : IntegrableOn (fun _ => M^2) (cb x) := integrableOn_const (by simp [cb_vol])
    refine (integral_mono (sq_int x _) hi fun y =>
      sq_le_sq.mpr ((h a (mem_filter.mp ha).1 y).trans (le_abs_self _))).trans_eq ?_
    simp [Measure.real]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)

private theorem six_le : 2 ≤ 6 := by decide

lemma six.dist {φ ψ : Sm} (h : six M (φ-ψ)) (hm : 0 ≤ M) (X : Finset Blk) :
    directionNorm 6 six_le X (restrictSmooth 6 six_le X φ -
      restrictSmooth 6 six_le X ψ) ≤ M := by
  rw [← map_sub]
  exact directionNorm_restrict_le _ hm fun x _ => C2_le _ hm fun a ha y _ =>
    h a (mem_mi.mpr (by omega)) y

lemma Same.approx {x y : ℕ → ℝ}
    (h : ∀ δ > (0:ℝ), ∃ c, ∀ᶠ k in atTop, |x k-c| ≤ δ ∧ |y k-c| ≤ δ) :
    Same x y := by
  refine Same.of_near (joint_of_approx fun δ hd => ?_) fun δ hd => ?_
  · obtain ⟨c,hc⟩ := h _ (half_pos hd)
    exact ⟨c,hc.mono fun k hk => hk.2.trans_lt (half_lt_self hd)⟩
  obtain ⟨c,hc⟩ := h _ (half_pos hd)
  filter_upwards [hc] with k hk
  rw [Real.norm_eq_abs]
  refine (abs_sub_le _ c _).trans ?_
  rw [abs_sub_comm c]
  exact (add_le_add hk.1 hk.2).trans_eq (add_halves _)

lemma Samples.point (hs : Samples u v) (x : E3) :
    Same (fun k => (u k:E3 → ℝ) x) (fun k => (v k:E3 → ℝ) x) := by
  obtain ⟨B,_,_,ha⟩ := hs
  apply Same.approx
  intro δ hd
  obtain ⟨φ,_,hp⟩ := ha _ hd
  exact ⟨(φ:E3 → ℝ) x,hp.mono fun _ hh => ⟨hh.1.val x,hh.2.val x⟩⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
