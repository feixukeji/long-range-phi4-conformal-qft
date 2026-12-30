import ConformalQFT.MeshBlocks
import ConformalPhi4.BMS.Pointwise

/-! Pointwise control on a small polymer from the fourth moment on the
remaining mesh sites and the continuous gradient energy. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling

noncomputable def sampleSet (H : ℕ) (Y : Finset Site) (x : Blk) := sites H x.pos \ Y

noncomputable def remaining (H : ℕ) (Y : Finset Site) (X : Finset Blk) :=
  ∑ x : X, ((sampleSet H Y x.val).card:ℝ) / (H:ℝ)^3

noncomputable def quartic {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (H : ℕ) (Y : Finset Site)
    (φ : BMS.Field σ hσ X) :=
  ∑ x : X, (∑ z ∈ sampleSet H Y x.val, (fieldTrace φ x (zeroIndex 2) (point H z).ofLp)^4) / (H:ℝ)^3

lemma point_in_cb {H : ℕ} (hH : Odd H) (x : Blk) {z : Site} (hz : z ∈ sites H x.pos) :
    (point H z).ofLp ∈ cb x := by
  intro i
  have h : |(point H z).ofLp i - (x.pos i : ℝ)| < 1/2 := (in_block hH _ _).mp hz i
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  constructor <;> linarith

section Anchor

variable {σ H : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {Y : Finset Site}

private lemma quartic_nonneg (H : ℕ) (Y : Finset Site) (φ : BMS.Field σ hσ X) :
    0 ≤ quartic H Y φ :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (by positivity)

/-- At least one retained sample has fourth power no larger than twice
the weighted sum. Strict comparison is only needed on one nonempty block. -/
private lemma sample_anchor (φ : BMS.Field σ hσ X) (hH : Odd H)
    (hv : (1/2:ℝ) ≤ remaining H Y X) :
    ∃ (x : X) (z : Site), z ∈ sampleSet H Y x.val ∧
      (fieldTrace φ x (zeroIndex 2) (point H z).ofLp)^4 ≤ 2 * quartic H Y φ := by
  have hex : ∃ x : X, (sampleSet H Y x.val).Nonempty := by
    by_contra h
    have he (x : X) : sampleSet H Y x.val = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hx => h ⟨x,hx⟩
    norm_num [remaining, he] at hv
  obtain ⟨x₀,h₀⟩ := hex
  by_contra! hn
  let A := 2 * quartic H Y φ
  have hA : 0 ≤ A := mul_nonneg zero_le_two (quartic_nonneg H Y φ)
  have hp : 0 < (H:ℝ)^3 := pow_pos (by exact_mod_cast hH.pos) _
  have hlt : remaining H Y X * A < quartic H Y φ := by
    have he (x : X) : ((sampleSet H Y x.val).card:ℝ) / (H:ℝ)^3 * A =
        (∑ _z ∈ sampleSet H Y x.val, A) / (H:ℝ)^3 := by
      rw [Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
    rw [remaining, Finset.sum_mul, quartic]
    simp_rw [he]
    refine Finset.sum_lt_sum (fun x _ => div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun z hz => (hn x z hz).le) hp.le) ⟨x₀, Finset.mem_univ _, ?_⟩
    exact div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty h₀ (hn x₀)) hp
  have h := (mul_le_mul_of_nonneg_right hv hA).trans_lt hlt
  unfold A at h
  linarith

open PointwiseEstimates in
private lemma scaled_mesh {L i : ℕ} (hL : 0 < L) (hp : IsPoly L i X) (h8 : X.card ≤ 8)
    (hH : Odd H) (hv : (1/2:ℝ) ≤ remaining H Y X) {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1)
    {φ : BMS.Field σ hσ X} {B : ℝ} (hB : 0 ≤ B) (h : PositiveBound φ B) :
    d ^ (1/4:ℝ) * directionNorm σ hσ X φ ≤ 2 + 2*d*quartic H Y φ + 96*B := by
  have hQ := quartic_nonneg H Y φ
  have hr : d ^ (1/4:ℝ) ≤ 1 := Real.rpow_le_one hd.1.le hd.2 (by norm_num)
  obtain ⟨z,w,hw,hval⟩ := sample_anchor φ hH hv
  have hw' := point_in_cb hH z.val (Finset.mem_sdiff.mp hw).1
  have hz := anchor_scaled hd.1 hd.2 hQ (hval.trans (le_add_of_nonneg_right zero_le_one))
  have hd₀ := hd.1
  refine scaled_norm_le φ (by positivity) (by positivity) ?_
  intro x a y hy
  by_cases ha : a.val = 0
  · rw [show a = zeroIndex 2 from Subtype.ext ha]
    have hosc := polymer_change hL hp h8 hB h x z hy (cb_sub_cube hw')
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans hosc
    have hscaled := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ d ^ (1/4:ℝ))
    linarith only [hz, hscaled, mul_le_of_le_one_left hB hr]
  · refine (mul_le_of_le_one_left (abs_nonneg _) hr).trans ((h x a ha y hy).trans ?_)
    linarith only [hB, mul_nonneg hd.1.le hQ]

end Anchor

open PointwiseEstimates CubeSobolev in
theorem pointwise_field_bound (n σ : ℕ) (hs : 4 ≤ σ) (κ γ : ℝ) (hk : 0 < κ) (hg : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L i : ℕ}, 0 < L → ∀ {Z : Finset Blk}, IsPoly L i Z → Z.card ≤ 8 →
      ∀ {H : ℕ}, Odd H → ∀ (Y : Finset Site), (1/2:ℝ) ≤ remaining H Y Z →
      ∀ d ∈ Ioc (0:ℝ) 1, ∀ (φ : BMS.Field σ ((by decide : 2 ≤ 4).trans hs) Z) (j : ℕ), j ≤ n →
      directionNorm σ _ Z φ ^ j ≤ K * d ^ (-(j : ℝ)/4) * Real.exp (γ * d * quartic H Y φ) * largeReg κ φ := by
  obtain ⟨C,hC,h⟩ := cube_sobolev σ hs
  have hA : 1 ≤ coefficient C κ γ := by
    unfold coefficient
    linarith [show 0 ≤ 2 / γ by positivity, show 0 ≤ 96 * C / κ by positivity]
  refine ⟨cost n (coefficient C κ γ), cost_pos n hA, ?_⟩
  intro L i hL Z hp h8 H hH Y hv d hd φ j hj
  have hG := gradient_nn φ
  have hQ := quartic_nonneg H Y φ
  have hb : PositiveBound φ (1 + C * gradientEnergy φ) := by
    intro x a ha y hy
    have h₁ := h φ x a y hy
    rw [if_neg ha, zero_add] at h₁
    exact (linearize _).trans (add_le_add_right h₁ _)
  have hd₀ := hd.1
  rw [largeReg, mul_assoc, ← Real.exp_add]
  refine absorb hA (by positivity) hd₀ (apply_nonneg _ _) hj ?_
  exact (scaled_mesh hL hp h8 hH hv hd (by positivity) hb).trans
    (field_linear hC hk hg hd₀ hG hQ)

end ConformalQFT.Lattice.Mesh
