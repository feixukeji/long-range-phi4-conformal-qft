import ConformalPhi4.WardOddTaylor

/-! 引理 9.7(c)(d) 的一次多项式和余项的 h 界。 -/
open Finset
namespace ConformalPhi4.Flow.Frame
open Tiling JetK JetN Fld
variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽]
  {L : ℕ} {F : Fld 𝔽 L} {X : Finset Blk} {y : Blk} {Fr : Frame F y}
  {b W : 𝔽 → ℝ} {S : Finset (Fin 3)} {B : ℝ}

theorem oddPoly_bound (hb : F.Nice X b) (hB : 0 ≤ B)
    (hbB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → JetK.J (fun s : ℝ => ((b (s • f) : ℝ) : ℂ)) 0 ≤ B)
    (h0 : 0 < W 0) (hWi : (W 0)⁻¹ ≤ 2^8) (h1 : ∀ x ∈ X, F.p x Fr.one ≤ 1)
    (hξ : ∀ x ∈ X, ∀ ν, F.p x (Fr.ξ ν) ≤ 15) (φ : 𝔽) :
    |Fr.oddPoly S b W φ| ≤ 2^14 * B * F.p y φ := by
  let c := 15 * 2^8 * B
  have hc : 0 ≤ c := by unfold c; positivity
  have hp := apply_nonneg (F.p y) φ
  have ha : |oddCoef b W Fr.one| ≤ c := oddCoef_bound hb hbB h0 hWi
    (fun x hx => (h1 x hx).trans (by norm_num))
  have hd (ν) : |oddCoef b W (Fr.ξ ν)| ≤ c := oddCoef_bound hb hbB h0 hWi (fun x hx => hξ x hx ν)
  have ht : (S.card:ℝ) ≤ 3 := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  rw [oddPoly_apply]
  refine (abs_add_le _ _).trans (le_trans
    (b := c * F.p y φ + 3 * (c * F.p y φ)) (add_le_add ?_ ?_) ?_)
  · rw [abs_mul]
    exact mul_le_mul ha (Fr.e_le φ) (abs_nonneg _) hc
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _ν ∈ S, c * F.p y φ) (sum_le_sum fun ν _ => ?_) ?_
    · rw [abs_mul]; exact mul_le_mul (hd ν) (Fr.d_le ν φ) (abs_nonneg _) hc
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (mul_nonneg hc hp)
  · unfold c
    linarith only [mul_nonneg hB hp]

theorem oddRest_bound (hy : y ∈ X) (hb : F.Nice X b) (hW : F.Nice X W) (hB : 0 ≤ B)
    {q : 𝔽 → ℝ} (hq : ∀ φ, 1 ≤ q φ) (hq0 : q 0 = 1)
    (hbB : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → JetK.J (fun s : ℝ => ((b (φ + s • f) : ℝ) : ℂ)) 0 ≤ B * q φ)
    (hWB : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → JetK.J (fun s : ℝ => ((W (φ + s • f) : ℝ) : ℂ)) 0 ≤ 2 ^ 8)
    (h0 : 0 < W 0) (hWi : (W 0)⁻¹ ≤ 2 ^ 8) (h1 : ∀ x ∈ X, F.p x Fr.one ≤ 1)
    (hξ : ∀ x ∈ X, ∀ ν, F.p x (Fr.ξ ν) ≤ 15) {φ f : 𝔽} (hf : ∀ x ∈ X, F.p x f ≤ 1) :
    JetK.J (fun s : ℝ => ((Fr.oddRest S b W (φ + s • f) : ℝ) : ℂ)) 0 ≤
      2^60 * B * ((1+F.p y φ)^4 * q φ) := by
  let p := Fr.oddPoly S b W
  let M := 2^14 * B
  let N := 1 + F.p y φ
  have hm : 0 ≤ M := by unfold M; positivity
  have hn : 1 ≤ N := le_add_of_nonneg_right (apply_nonneg _ _)
  have hp (ψ) : |p ψ| ≤ M * F.p y ψ := oddPoly_bound hb hB
    (fun v hv => by simpa only [zero_add,hq0,mul_one] using hbB 0 v hv) h0 hWi h1 hξ ψ
  have he : (fun s : ℝ => ((p (φ + s • f) : ℝ) : ℂ)) =
      fun s : ℝ => (p φ : ℂ) + (s : ℂ) * (p f : ℂ) := by
    funext s; rw [map_add,map_smul,smul_eq_mul]; push_cast; rfl
  have hd : D2at (fun s : ℝ => ((p (φ + s • f) : ℝ) : ℂ)) 0 := by
    rw [he]
    unfold D2at
    exact contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
  have hj : JetK.J (fun s : ℝ => ((p (φ + s • f) : ℝ) : ℂ)) 0 ≤ 4 * (M * N) := by
    rw [he]
    have hn0 := zero_le_one.trans hn
    have hp0 := apply_nonneg (F.p y) φ
    refine (Jn_entire (H := fun z => (p φ : ℂ) + z * (p f : ℂ)) (by fun_prop)
      (M := 2*(M*N)) (by positivity) (fun z hz => ?_) nj).trans_eq (by ring)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (add_le_add (hp φ) (mul_le_mul hz ((hp f).trans (mul_le_of_le_one_right hm (hf y hy)))
      (abs_nonneg _) (by norm_num))).trans ?_
    unfold N
    linarith only [mul_nonneg hm hp0]
  have hh := J_sub_le (hb.d2 φ f 0) (hd.mul (hW.d2 φ f 0))
  have hm' := (J_mul_le hd (hW.d2 φ f 0)).trans
    (mul_le_mul hj (hWB φ f hf) (J_nonneg _ _) (by have := zero_le_one.trans hn; positivity))
  simp only [oddRest, Complex.ofReal_sub, Complex.ofReal_mul]
  refine hh.trans ((add_le_add (hbB φ f hf) hm').trans ?_)
  have ht : N ≤ N^4 * q φ :=
    (le_self_pow₀ hn (by decide : 4 ≠ 0)).trans
      (le_mul_of_one_le_right (by have := zero_le_one.trans hn; positivity) (hq φ))
  have hq' : q φ ≤ N^4 * q φ := le_mul_of_one_le_left (zero_le_one.trans (hq φ)) (one_le_pow₀ hn)
  change B * q φ + 4 * (M*N) * 2^8 ≤ 2^60 * B * (N^4*q φ)
  unfold M
  linarith only [mul_le_mul_of_nonneg_left ht hB,mul_le_mul_of_nonneg_left hq' hB,
    mul_nonneg hB (zero_le_one.trans (hq φ))]

end ConformalPhi4.Flow.Frame
