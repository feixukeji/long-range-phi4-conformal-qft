import ConformalPhi4.UV.Prefix.Terminal

/-! 只改变一个块上的裸权和碰到该块的聚合物。
先从每项提出同一个势差指数，再按零背景的洞比值求和。 -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Extraction Ins Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

local instance (priority := high) gasShiftEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {v v' : Site a → ℂ} {K K' : Pol a ℂ} {x : Site a}

lemma gas_rescale (r : ℂ) (hr : r ≠ 0) (hv : v' x = r * v x)
    (hoff : ∀ y, y ≠ x → v' y = v y) :
    Z v' K' = r * Z v (fun X => if x ∈ X then r⁻¹ * K' X else K' X) := by
  let c (i : Site a) := if i = x then r else 1
  have hc (i : Site a) : c i ≠ 0 := by unfold c; split; exacts [hr,one_ne_zero]
  have he (X : Finset (Site a)) : ∏ i ∈ X, c i = if x ∈ X then r else 1 := by
    by_cases hx : x ∈ X
    · rw [if_pos hx,prod_eq_single_of_mem x hx (fun y _ hy => if_neg hy)]
      exact if_pos rfl
    rw [if_neg hx]
    exact prod_eq_one fun i hi => if_neg (by rintro rfl; contradiction)
  have hv' : (fun i => (c i)⁻¹ * v' i) = v := by
    funext i; by_cases hi : i = x
    · subst i; simp [c,hv,hr]
    simp [c,hi,hoff i hi]
  unfold Z
  rw [gas_vacuum adj_refl univ v' c hc,he,if_pos (mem_univ _),hv']
  refine congrArg (r * ·) (congrArg (gasOn Adj univ v) (funext fun X => ?_))
  rw [he]; split <;> simp

lemma gas_error {r : ℂ} (hn : Z v K ≠ 0) (hr : r ≠ 0)
    (hv : v' x = r * v x) (hoff : ∀ y, y ≠ x → v' y = v y)
    (hk : ∀ X, x ∉ X → K' X = K X)
    (hh : ∀ X, ‖ratio v K X‖ ≤ (2:ℝ)^X.card) :
    ‖Z v' K' / Z v K / r - 1‖ ≤
      ‖r⁻¹‖ * rootSum 2 (fun X => ‖K' X‖) x + rootSum 2 (fun X => ‖K X‖) x := by
  let H : Pol a ℂ := fun X => if x ∈ X then r⁻¹ * K' X else K' X
  have ha : At x (H-K) := by
    intro X hx; simp [H,hx,hk X hx]
  have he := gas_rescale (K' := K') r hr hv hoff
  change Z v' K' = r * Z v H at he
  have hu : Z v H - Z v K = Marked v K (H-K) :=
    gas_sub adj_refl (fun _ _ => adj_symm) univ v ha
  rw [he,mul_div_assoc,mul_div_cancel_left₀ _ hr,← div_self hn,← sub_div,hu,marked_ratio]
  have eq : (univ : Finset (Site a)).powerset.filter (fun X => x ∈ X) =
      univ.filter (fun X => x ∈ X) := by rw [powerset_univ]
  unfold rootSum
  rw [eq,← sum_filter_of_ne (p := fun X => x ∈ X)
    (fun X _ => by contrapose; intro hx; rw [ha X hx,zero_mul]),
    mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun X hx => ?_)
  rw [norm_mul,Pi.sub_apply,show H X = _ from if_pos (mem_filter.mp hx).2]
  exact (mul_le_mul (norm_sub_le _ _) (hh X) (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by rw [norm_mul]; ring)

lemma log_relative {Z Z' r δ : ℝ} (hz : 0 < Z) (hz' : 0 < Z') (hδ : δ ≤ 1/2)
    (he : ‖(Z':ℂ) / Z / (Real.exp r : ℂ) - 1‖ ≤ δ) :
    |Real.log Z' - Real.log Z - r| ≤ 2*δ := by
  let u := Z'/Z/Real.exp r
  have hp : 0 < u := by unfold u; positivity
  have hh : |u-1| ≤ δ := by
    rw [← Complex.ofReal_div,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at he
    exact he
  have hlog : Real.log u = Real.log Z' - Real.log Z - r := by
    rw [show u = Z'/Z/Real.exp r from rfl,Real.log_div (by positivity) (by positivity),
      Real.log_div hz'.ne' hz.ne',Real.log_exp]
  have h₁ : 1/2 ≤ u := by linarith [(abs_le.mp hh).1]
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  have h₃ : u⁻¹ - 1 ≤ 2*δ := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
    nlinarith [(abs_le.mp hh).1,(abs_nonneg _).trans hh]
  rw [← hlog,abs_le]
  constructor <;> linarith [Real.log_le_sub_one_of_pos hp,(abs_le.mp hh).2,(abs_nonneg _).trans hh]

end
end ConformalPhi4.Volume
