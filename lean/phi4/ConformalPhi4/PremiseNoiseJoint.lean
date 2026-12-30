import ConformalPhi4.PremiseNoiseCovariance

/-! Joint moments of finite families of noise cells. -/

open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace

namespace ConformalPhi4.Flow.FC

open Tiling ConformalPhi4.Lattice Reveal

private theorem integral_Nz_cell (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (a : Pos) (F : Sm → ℝ) (hF : Measurable F) :
    let N := Nz D P hL h180 i
    (∫ ω, F (N.ζ a ω) ∂N.P) = ∫ ξ, F (D.Ic L ⟨i, a⟩ ξ) ∂stdγ ℕ := by
  let e := fun ω : Pos → Xc => ω a
  let f := fun ξ : Xc => F (D.Ic L ⟨i, a⟩ ξ)
  have he := measurePreserving_eval_infinitePi (fun _ : Pos => stdγ ℕ) a
  have hmap : Measure.map e (Measure.infinitePi (fun _ : Pos => stdγ ℕ)) = stdγ ℕ := he.map_eq
  have hf : Measurable f := hF.comp (D.Ic_meas (L := L) ⟨i, a⟩)
  change (∫ ω, f (e ω) ∂Measure.infinitePi (fun _ : Pos => stdγ ℕ)) = ∫ ξ, f ξ ∂stdγ ℕ
  rw [← integral_map (φ := e) (f := f) he.aemeasurable hf.aestronglyMeasurable, hmap]

private theorem Ic_integral_eval (D : CD) (L : ℕ) (a : Blk) (x : E3) :
    ∫ ξ, (D.Ic L a ξ : E3 → ℝ) x ∂stdγ ℕ = 0 := by
  have h := (D.GG L a).pw_Li [] x
  simp only [pw_nil] at h
  exact (integral_congr_ae h).trans ((D.GG L a).Li_mean _)

private theorem Ic_integral_eval_mul (D : CD) {L : ℕ} (hL : 0 < L) (a : Blk) (x y : E3) :
    (∫ ξ, (D.Ic L a ξ : E3 → ℝ) x * (D.Ic L a ξ : E3 → ℝ) y ∂stdγ ℕ) =
      ⟪(D.ker hL a).k x, (D.ker hL a).k y⟫_ℝ := by
  have h : (fun ξ => (D.Ic L a ξ : E3 → ℝ) x * (D.Ic L a ξ : E3 → ℝ) y) =ᵐ[stdγ ℕ]
      fun ξ => (D.GG L a).Li (((D.GG L a).K.Dw []).k x) ξ *
        (D.GG L a).Li (((D.GG L a).K.Dw []).k y) ξ := by
    filter_upwards [(D.GG L a).pw_Li [] x, (D.GG L a).pw_Li [] y] with ξ hx hy
    exact congrArg₂ (· * ·) hx hy
  calc
    _ = _ := integral_congr_ae h
    _ = _ := by rw [GF.Li_integral_mul]; simp only [Kr.Dw, D.GG_K hL a]

private theorem Nz_cell_hasGaussianLaw (D : CD) (P : CPar) {L : ℕ} (hL : Odd L)
    (h180 : 180 ≤ L) (i : ℕ) (a : Pos) (x : E3) :
    let N := Nz D P hL h180 i
    HasGaussianLaw (fun ω => (N.ζ a ω : E3 → ℝ) x) N.P := by
  have h := (Nz_isGaussianProcess D P hL h180 i {a}).hasGaussianLaw_eval x
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  change ((Nz D P hL h180 i).fs {a} ω : E3 → ℝ) x = _
  change (evl x) (∑ c ∈ ({a} : Finset Pos), (Nz D P hL h180 i).ζ c ω) =
    (evl x) ((Nz D P hL h180 i).ζ a ω)
  exact congrArg (evl x) (sum_singleton (fun c : Pos => (Nz D P hL h180 i).ζ c ω) a)

/-- The actual finite noise field is centered. -/
theorem Nz_integral_eval (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (A : Finset Pos) (x : E3) :
    let N := Nz D P hL h180 i
    ∫ ω, (N.fs A ω : E3 → ℝ) x ∂N.P = 0 := by
  let N := Nz D P hL h180 i
  have hg (a : Pos) : HasGaussianLaw (fun ω => (N.ζ a ω : E3 → ℝ) x) N.P :=
    Nz_cell_hasGaussianLaw D P hL h180 i a x
  have he : (fun ω => (N.fs A ω : E3 → ℝ) x) = fun ω => ∑ a ∈ A, (N.ζ a ω : E3 → ℝ) x := by
    funext ω
    change (evl x) (∑ a ∈ A, N.ζ a ω) = ∑ a ∈ A, (evl x) (N.ζ a ω)
    exact map_sum _ _ _
  change (∫ ω, (N.fs A ω : E3 → ℝ) x ∂N.P) = _
  rw [he, integral_finsetSum A (fun a _ => (hg a).integrable)]
  exact sum_eq_zero fun a _ => (integral_Nz_cell D P hL h180 i a _ (ev_meas_at x)).trans (Ic_integral_eval D L _ x)

/-- The joint covariance of the actual finite field is the sum of the cell kernel pairings. -/
theorem Nz_integral_eval_mul (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (A : Finset Pos) (x y : E3) :
    let N := Nz D P hL h180 i
    (∫ ω, (N.fs A ω : E3 → ℝ) x * (N.fs A ω : E3 → ℝ) y ∂N.P) =
      ∑ a ∈ A, ⟪(D.ker hL.pos ⟨i, a⟩).k x, (D.ker hL.pos ⟨i, a⟩).k y⟫_ℝ := by
  classical
  let N := Nz D P hL h180 i
  let E (a : Pos) (z : E3) (ω : N.Ω) := (N.ζ a ω : E3 → ℝ) z
  have hg (a : Pos) (z : E3) : HasGaussianLaw (E a z) N.P :=
    Nz_cell_hasGaussianLaw D P hL h180 i a z
  have hm (a : Pos) (z : E3) : Measurable (E a z) := (ev_meas_at z).comp (N.meas a)
  have hz (a : Pos) (z : E3) : ∫ ω, E a z ω ∂N.P = 0 :=
    (integral_Nz_cell D P hL h180 i a _ (ev_meas_at z)).trans (Ic_integral_eval D L _ z)
  have hi (a b : Pos) : Integrable (fun ω => E a x ω * E b y ω) N.P :=
    (hg a x).memLp_two.integrable_mul (hg b y).memLp_two
  have he (z : E3) (ω : N.Ω) : (N.fs A ω : E3 → ℝ) z = ∑ a ∈ A, E a z ω := by
    change (evl z) (∑ a ∈ A, N.ζ a ω) = ∑ a ∈ A, (evl z) (N.ζ a ω)
    exact map_sum _ _ _
  change (∫ ω, (N.fs A ω : E3 → ℝ) x * (N.fs A ω : E3 → ℝ) y ∂N.P) = _
  simp_rw [he, sum_mul, mul_sum]
  rw [integral_finsetSum A (fun a _ => integrable_finsetSum A fun b _ => hi a b)]
  refine sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum A (fun b _ => hi a b), sum_eq_single_of_mem a ha]
  · exact (integral_Nz_cell D P hL h180 i a _ ((ev_meas_at x).mul (ev_meas_at y))).trans
      (Ic_integral_eval_mul D hL.pos _ x y)
  · intro b hb hba
    have hind : IndepFun (E a x) (E b y) N.P :=
      (N.indep.indepFun hba.symm).comp (ev_meas_at x) (ev_meas_at y)
    rw [hind.integral_fun_mul_eq_mul_integral (hm a x).aestronglyMeasurable (hm b y).aestronglyMeasurable,
      hz, zero_mul]

/-- Positive layers have the actual joint point covariance of the normalized shell. -/
theorem normalizedNz_covariance_Gk (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    {i : ℕ} (hi : i ≠ 0) {b : Blk} (hb : b.lev = i) {x : E3} (hx : x ∈ cb b) (y : E3)
    (A : Finset Pos) (hA : (Nz D P hL h180 i).nr b ⊆ A) :
    let N := Nz D P hL h180 i
    let r := (L : ℝ) ^ i
    (∫ ω, (r ^ D.Δ * (N.fs A ω : E3 → ℝ) (r • x)) * (r ^ D.Δ * (N.fs A ω : E3 → ℝ) (r • y)) ∂N.P) =
      Cov141.Gk volume (2 * D.Δ) (Cov141.cv volume D.g) (Cov141.cv volume D.ρ) L r⁻¹ (x - y) := by
  let r := (L : ℝ) ^ i
  have hr : 0 < r := pow_pos (by exact_mod_cast hL.pos) _
  have hs : (r ^ D.Δ) ^ 2 = r ^ (2 * D.Δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_comm D.Δ]
    norm_num
  let N := Nz D P hL h180 i
  change (∫ ω, (r ^ D.Δ * (N.fs A ω : E3 → ℝ) (r • x)) *
    (r ^ D.Δ * (N.fs A ω : E3 → ℝ) (r • y)) ∂N.P) = _
  have hpoint (ω : N.Ω) : (r ^ D.Δ * (N.fs A ω : E3 → ℝ) (r • x)) *
        (r ^ D.Δ * (N.fs A ω : E3 → ℝ) (r • y)) =
      r ^ (2 * D.Δ) * ((N.fs A ω : E3 → ℝ) (r • x) * (N.fs A ω : E3 → ℝ) (r • y)) := by
    rw [← hs]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have h := Nz_integral_eval_mul D P hL h180 i A (r • x) (r • y)
  dsimp only at h
  change _ * (∫ ω, ((Nz D P hL h180 i).fs A ω : E3 → ℝ) (r • x) *
    ((Nz D P hL h180 i).fs A ω : E3 → ℝ) (r • y) ∂(Nz D P hL h180 i).P) = _
  rw [h]
  exact normalizedNz_kernel_inner_Gk D P hL h180 hi hb hx y A hA

end ConformalPhi4.Flow.FC
