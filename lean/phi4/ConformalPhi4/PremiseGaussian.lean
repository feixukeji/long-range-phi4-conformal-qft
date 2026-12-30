import ConformalPhi4.PremiseCovariance
import ConformalPhi4.NoiseInst
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! 有限胞腔涨落的规范坐标方差。 -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped ProbabilityTheory
open scoped ENNReal
open scoped InnerProductSpace

namespace ConformalPhi4.Flow.FC

open Tiling ConformalPhi4.Lattice Reveal

private theorem cell_exp (D : CD) {L : ℕ} (hL : 0 < L) (x : E3) (c : Blk) (t : ℝ) :
    (∫ ξ, Real.exp (t * (D.Ic L c ξ : E3 → ℝ) x) ∂(stdγ ℕ)) =
      Real.exp (t ^ 2 * ‖(D.ker hL c).k x‖ ^ 2 / 2) := by
  rw [← D.GG_K hL c, ← ((D.GG L c).Li_exp ((D.GG L c).K.k x) t).2]
  apply integral_congr_ae
  filter_upwards [(D.GG L c).pw_Li [] x] with ξ hξ
  exact congrArg (fun t' : ℝ => Real.exp (t * t')) hξ

/-- 第 i 层有限胞腔的规范场点值的矩母函数。 -/
theorem normalizedNz_mgf (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (A : Finset Pos) (x : E3) (t : ℝ) :
    let N := Nz D P hL h180 i
    let r := (L : ℝ) ^ i
    (∫ sample, Real.exp (t * r ^ D.Δ * (N.fs A sample : E3 → ℝ) (r • x)) ∂N.P) =
      Real.exp ((t * r ^ D.Δ) ^ 2 *
        (∑ a ∈ A, ‖(D.ker hL.pos ⟨i, a⟩).k (r • x)‖ ^ 2) / 2) := by
  classical
  let N := Nz D P hL h180 i
  let r := (L : ℝ) ^ i
  let y := r • x
  let s := t * r ^ D.Δ
  change (∫ sample, Real.exp (s * (N.fs A sample : E3 → ℝ) y) ∂N.P) =
    Real.exp (s ^ 2 * (∑ a ∈ A, ‖(D.ker hL.pos ⟨i, a⟩).k y‖ ^ 2) / 2)
  let f : Sm → ℝ := fun φ => Real.exp (s * (φ : E3 → ℝ) y)
  have hf : Measurable f := ((ev_meas_at y).const_mul s).exp
  let F := fun a : A => fun sample : N.Ω => f (N.ζ a.val sample)
  have hi : iIndepFun F N.P :=
    (iIndepFun.precomp (g := Subtype.val) Subtype.val_injective N.indep).comp (fun _ => f)
      (fun _ => hf)
  have hF (a : A) : Measurable (F a) := hf.comp (N.meas a.val)
  have heval (sample : N.Ω) :
      Real.exp (s * (N.fs A sample : E3 → ℝ) y) = ∏ a : A, F a sample := by
    have hs : (N.fs A sample : E3 → ℝ) y = ∑ a ∈ A, (N.ζ a sample : E3 → ℝ) y := by
      change (evl y) (∑ a ∈ A, N.ζ a sample) = ∑ a ∈ A, (evl y) (N.ζ a sample)
      rw [map_sum]
    rw [hs, mul_sum, Real.exp_sum]
    exact (Finset.prod_coe_sort A (fun a => Real.exp (s * (N.ζ a sample : E3 → ℝ) y))).symm
  rw [show (fun sample => Real.exp (s * (N.fs A sample : E3 → ℝ) y)) = fun sample => ∏ a : A, F a sample
    from funext heval, hi.integral_fun_prod_eq_prod_integral (fun a => (hF a).aestronglyMeasurable)]
  have hm (a : A) : ∫ sample, F a sample ∂N.P = Real.exp (s ^ 2 * ‖(D.ker hL.pos ⟨i, a.val⟩).k y‖ ^ 2 / 2) := by
    let p := fun sample : Pos → Xc => sample a.val
    have hp := measurePreserving_eval_infinitePi (fun _ : Pos => stdγ ℕ) a.val
    have hg : AEStronglyMeasurable (fun ξ => f (D.Ic L ⟨i, a.val⟩ ξ)) (stdγ ℕ) :=
      (hf.comp (D.Ic_meas _)).aestronglyMeasurable
    change (∫ sample : Pos → Xc, f (D.Ic L ⟨i, a.val⟩ (p sample)) ∂Measure.infinitePi
      (fun _ : Pos => stdγ ℕ)) = _
    have hmap : Measure.map p (Measure.infinitePi (fun _ : Pos => stdγ ℕ)) = stdγ ℕ := hp.map_eq
    have hgMap : AEStronglyMeasurable (fun ξ => f (D.Ic L ⟨i, a.val⟩ ξ))
        (Measure.map p (Measure.infinitePi (fun _ : Pos => stdγ ℕ))) := by
      rw [hmap]
      exact hg
    rw [← integral_map (φ := p) (f := fun ξ => f (D.Ic L ⟨i, a.val⟩ ξ))
       hp.measurable.aemeasurable hgMap, hmap]
    exact cell_exp D hL.pos y ⟨i, a.val⟩ s
  simp only [hm, ← Real.exp_sum]
  congr 1
  rw [← sum_div, ← mul_sum, Finset.sum_coe_sort A (fun a => ‖(D.ker hL.pos ⟨i, a⟩).k y‖ ^ 2)]


private theorem law_of_gaussian_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X) {v : ℝ} (hv : 0 ≤ v)
    (hmgf : ∀ t, mgf X μ t = Real.exp (t ^ 2 * v / 2)) :
    μ.map X = gaussianReal 0 v.toNNReal := by
  have hI : integrableExpSet X μ = Set.univ := by
    refine eq_univ_of_forall fun t => ?_
    change Integrable (fun sample => Real.exp (t * X sample)) μ
    by_contra h
    exact (Real.exp_pos (t ^ 2 * v / 2)).ne ((integral_undef h).symm.trans (hmgf t))
  have he : mgf X μ = mgf id (gaussianReal 0 v.toNNReal) := by
    funext t
    rw [hmgf, mgf_id_gaussianReal, Real.coe_toNNReal _ hv]
    simp [mul_comm]
  have heC := eqOn_complexMGF_of_mgf he
  rw [hI, interior_univ] at heC
  have hC : complexMGF X μ = complexMGF id (gaussianReal 0 v.toNNReal) :=
    funext fun z => heC (mem_univ z.re)
  have h := Measure.ext_of_complexMGF_eq hm.aemeasurable aemeasurable_id hC
  rwa [Measure.map_id] at h

namespace GF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : GF H)

/-- A white-noise linear functional has the centered Gaussian law with its Hilbert variance. -/
theorem Li_law (v : H) : (stdγ ℕ).map (G.Li v) = gaussianReal 0 (‖v‖ ^ 2).toNNReal :=
  law_of_gaussian_mgf (G.Li_meas v) (sq_nonneg _) fun t => (G.Li_exp v t).2

theorem Li_mean (v : H) : ∫ ξ, G.Li v ξ ∂stdγ ℕ = 0 := by
  calc
    _ = ∫ x : ℝ, x ∂(stdγ ℕ).map (G.Li v) :=
      (integral_map (G.Li_meas v).aemeasurable (aestronglyMeasurable_id (μ := (stdγ ℕ).map (G.Li v)))).symm
    _ = _ := by rw [G.Li_law, integral_id_gaussianReal]

theorem Li_integral_mul (v w : H) :
    ∫ ξ, G.Li v ξ * G.Li w ξ ∂stdγ ℕ = ⟪v, w⟫_ℝ := by
  have hvar (z : H) : Var[G.Li z; stdγ ℕ] = ‖z‖ ^ 2 := by
    rw [← variance_id_map (G.Li_meas z).aemeasurable, G.Li_law, variance_id_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg _)]
  have hLp (z : H) : MemLp (G.Li z) 2 (stdγ ℕ) := by
    have h : HasGaussianLaw (G.Li z) (stdγ ℕ) := ⟨by rw [G.Li_law]; infer_instance⟩
    exact h.memLp_two
  have hs : G.Li (v + w) =ᵐ[stdγ ℕ] G.Li v + G.Li w := by
    filter_upwards [G.Li_comb 1 1 v w] with ξ hξ
    change G.Li (v + w) ξ = G.Li v ξ + G.Li w ξ
    simpa using hξ
  have h := variance_congr hs
  rw [variance_add (hLp v) (hLp w), hvar, hvar, hvar, norm_add_sq_real, covariance] at h
  simp only [G.Li_mean, sub_zero] at h
  linarith

private theorem Li_finsetSum {ι : Type*} (I : Finset ι) (r : ι → ℝ) (v : ι → H) :
    G.Li (∑ i ∈ I, r i • v i) =ᵐ[stdγ ℕ] fun ξ => ∑ i ∈ I, r i * G.Li (v i) ξ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    filter_upwards [G.Li_comb 0 0 (0 : H) 0] with ξ hξ
    simpa using hξ
  | insert i I hi hI =>
    simp only [sum_insert hi]
    filter_upwards [G.Li_comb (r i) 1 (v i) (∑ j ∈ I, r j • v j), hI] with ξ hξ hξ'
    simpa [hξ'] using hξ

/-- Finite point evaluations of a single cell are jointly Gaussian. -/
theorem isGaussianProcess_I : IsGaussianProcess (fun (x : E3) (ξ : Xc) => (G.I ξ : E3 → ℝ) x) (stdγ ℕ) where
  hasGaussianLaw I := by
    classical
    refine ⟨isGaussian_of_map_eq_gaussianReal fun l => ?_⟩
    let r (i : I) := l (Pi.single i 1)
    let V := ∑ i : I, r i • G.K.k i.val
    refine ⟨0, (‖V‖ ^ 2).toNNReal, ?_⟩
    have hmeas : Measurable (fun ξ => I.restrict (G.I ξ : E3 → ℝ)) :=
      measurable_pi_lambda _ fun i => (ev_meas_at i.val).comp G.I_meas
    rw [Measure.map_map l.continuous.measurable hmeas, ← G.Li_law V]
    apply Measure.map_congr
    have h (i : I) : ∀ᵐ ξ ∂stdγ ℕ, (G.I ξ : E3 → ℝ) i.val = G.Li (G.K.k i.val) ξ := G.pw_Li [] i.val
    filter_upwards [ae_all_iff.2 h, G.Li_finsetSum univ r (fun i : I => G.K.k i.val)] with ξ hξ hV
    rw [hV]
    change l (I.restrict (G.I ξ : E3 → ℝ)) = _
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) l (I.restrict (G.I ξ : E3 → ℝ))]
    refine sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, Finset.restrict_def, r]
    rw [show Pi.single i ((G.I ξ : E3 → ℝ) i.val) =
      ((G.I ξ : E3 → ℝ) i.val) • (Pi.single i 1 : I → ℝ) by
        funext j
        by_cases hj : j = i <;> simp [Pi.single_apply, hj], map_smul, smul_eq_mul, hξ i, mul_comm]

end GF

/-- Finite-cell fields have Gaussian finite dimensional distributions. -/
theorem Nz_isGaussianProcess (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (A : Finset Pos) :
    let N := Nz D P hL h180 i
    IsGaussianProcess (fun (x : E3) (ω : N.Ω) => (N.fs A ω : E3 → ℝ) x) N.P := by
  classical
  let N := Nz D P hL h180 i
  refine ⟨fun I => ?_⟩
  let F := fun a : A => fun ω : N.Ω => I.restrict (N.ζ a.val ω : E3 → ℝ)
  have hm : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
    measurable_pi_lambda _ fun x => ev_meas_at x
  have hind : iIndepFun F N.P :=
    (iIndepFun.precomp (g := Subtype.val) Subtype.val_injective N.indep).comp (fun _ => _) (fun _ => hm)
  have hg (a : A) : HasGaussianLaw (F a) N.P := by
    constructor
    let ev := fun sample : Pos → Xc => sample a.val
    let W := fun ξ : Xc => I.restrict (D.Ic L ⟨i, a.val⟩ ξ : E3 → ℝ)
    have hmap := measurePreserving_eval_infinitePi (fun _ : Pos => stdγ ℕ) a.val
    have hev : Measurable ev := hmap.measurable
    have hW : Measurable W := hm.comp (D.Ic_meas _)
    have hmap' : (Measure.infinitePi (fun _ : Pos => stdγ ℕ)).map ev = stdγ ℕ := hmap.map_eq
    change IsGaussian ((Measure.infinitePi (fun _ : Pos => stdγ ℕ)).map (W ∘ ev))
    rw [← Measure.map_map hW hev, hmap']
    exact ((D.GG L ⟨i, a.val⟩).isGaussianProcess_I.hasGaussianLaw I).isGaussian_map
  have he : (fun ω : N.Ω => I.restrict (N.fs A ω : E3 → ℝ)) = fun ω => ∑ a : A, F a ω := by
    funext ω x
    change (evl x.val) (∑ a ∈ A, N.ζ a ω) = _
    rw [map_sum, ← sum_coe_sort]
    simp only [Finset.sum_apply, F, Finset.restrict_def]
    rfl
  rw [he]
  exact hind.hasGaussianLaw_fun_sum hg

/-- 规范坐标中的单点有限胞腔涨落是中心高斯，其方差是胞腔核平方和。 -/
theorem normalizedNz_law (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (A : Finset Pos) (x : E3) :
    let N := Nz D P hL h180 i
    let r := (L : ℝ) ^ i
    N.P.map (fun sample => r ^ D.Δ * (N.fs A sample : E3 → ℝ) (r • x)) =
      gaussianReal 0 ((r ^ D.Δ) ^ 2 *
        ∑ a ∈ A, ‖(D.ker hL.pos ⟨i, a⟩).k (r • x)‖ ^ 2).toNNReal := by
  classical
  let N := Nz D P hL h180 i
  let r := (L : ℝ) ^ i
  let X := fun sample : N.Ω => r ^ D.Δ * (N.fs A sample : E3 → ℝ) (r • x)
  let v := (r ^ D.Δ) ^ 2 * ∑ a ∈ A, ‖(D.ker hL.pos ⟨i, a⟩).k (r • x)‖ ^ 2
  change N.P.map X = gaussianReal 0 v.toNNReal
  have hm : Measurable X := measurable_const.mul ((ev_meas_at (r • x)).comp (N.fs_meas A))
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hmgf : ∀ t, mgf X N.P t = Real.exp (t ^ 2 * v / 2) := by
    intro t
    have h := normalizedNz_mgf D P hL h180 i A x t
    simp only at h
    simp only [mgf, X, ← mul_assoc]
    rw [h]
    congr 1
    dsimp [v, r]
    ring
  exact law_of_gaussian_mgf hm hv hmgf

end ConformalPhi4.Flow.FC
