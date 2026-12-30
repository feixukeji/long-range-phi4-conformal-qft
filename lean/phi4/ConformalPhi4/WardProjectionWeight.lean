import ConformalPhi4.WardProjectionSmall

/-! Both classes of input polymers pay the same contraction after weighting. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hh : 0 < activityRadius c gbar)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  (ho : Odd L) (hl : 32 ≤ L) (he : e ≤ 1/5)
  (hz : IsPoly L 1 Z) (hsmall : Z.card ≤ 8)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
variable {g m : ℂ} {y : Blk} {n : ℕ}
  (ha : 0 ≤ fluctuationStrength L e κ')
  (hc : InCouplingRange A gbar (1/6) g m)
  (hv : ‖densityZero g m (ctAt L e D.cov)‖ ≤ Real.log 2)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hn : n = 1 ∨ n = 2 ∧ ∀ X φ, w X (-φ) = w X φ)

def loss (G : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4096:ℝ)^8) * matchCost * (1+ENNReal.ofReal G*2)

lemma loss_one (G : ℝ) : 1 ≤ loss G :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (ENNReal.one_le_ofReal.mpr (by norm_num))
      (show 1 ≤ matchCost from le_self_add)) le_self_add

lemma loss_fin (G : ℝ) : loss G ≠ ⊤ := by unfold loss matchCost; finiteness

lemma low_weight {a b : ℝ≥0∞} {N M : ℕ} {w W : ℝ≥0∞}
    (hc : W * (2^N * 2^M) ≤ ENNReal.ofReal ((4096:ℝ)^8)*w) :
    W * (ENNReal.ofReal G * 2^M * (2 * a * (matchCost * (2^N * b)))) ≤
      (loss G*a) * (w*b) ∧
    W * (a * (matchCost * (2^N * b)) * 2^M) ≤ (loss G*a) * (w*b) := by
  have hm {u : ℝ≥0∞} (hu : u ≤ 1 + ENNReal.ofReal G*2) :
      W*(2^N*2^M) * (matchCost*u*(a*b)) ≤ loss G*a*(w*b) := by
    refine (mul_le_mul hc (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu zero_le) zero_le) zero_le zero_le).trans_eq ?_
    unfold loss; ac_rfl
  constructor
  · exact le_trans (le_of_eq (by ac_rfl)) (hm le_add_self)
  · have h := hm le_self_add
    rw [mul_one] at h
    exact le_trans (le_of_eq (by ac_rfl)) h

lemma large_weight (ho : Odd L) (hL : (4096:ℝ)^9 ≤ L) (hx : IsPoly L 0 X)
    (he : X.image (up (L := L)) = Z) (h9 : 9 ≤ X.card) (hd : (n:ℝ)*d ≤ 4)
    (G : ℝ) (b : ℝ≥0∞) :
    polymerWeight L 0 Z * ((2^X.card * 2^Z.card)*b) ≤
      (loss G * ENNReal.ofReal (((L:ℝ)^(-d))^n)) * (polymerWeight L 0 X * b) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hp : 0 < (L:ℝ) := zero_lt_one.trans_le hl
  have h₁ : 1 ≤ ENNReal.ofReal ((L:ℝ)^4) * ENNReal.ofReal (((L:ℝ)^(-d))^n) := by
    rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_natCast (L:ℝ) 4,← Real.rpow_add hp]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hl (by push_cast; linarith))
  have hc := cover_large ho hL (by norm_num : (0:ℝ) ≤ 10) hx he h9
  have h₂ := (le_mul_of_one_le_right (show 0 ≤ polymerWeight L 0 Z *
    ((2:ℝ≥0∞)^X.card * 2^Z.card) from zero_le) h₁)
  rw [← mul_assoc _ (ENNReal.ofReal ((L:ℝ)^4))] at h₂
  rw [← mul_assoc,← mul_assoc _ (polymerWeight L 0 X)]
  refine mul_le_mul_of_nonneg_right (h₂.trans ?_) zero_le
  refine (mul_le_mul_of_nonneg_right hc zero_le).trans ?_
  rw [mul_comm, mul_assoc (loss G)]
  exact le_mul_of_one_le_left zero_le (loss_one _)

def factor (n : ℕ) (L : ℕ) (e G : ℝ) :=
  loss G * ENNReal.ofReal (((L:ℝ)^(-scalingDimension e))^n)

include H hk hh hg hd ho hl he hz ha hc hv hf ht hn in
theorem weighted_piece (hL : (4096:ℝ)^9 ≤ L) (he₀ : 0 ≤ e)
    (hX : X ∈ legalFibre L y Z) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := piece ho e D.cov M.P g m w Z X
    let a := factor n L e G
    Regular F ∧
    polymerWeight L 0 Z * fieldNorm h κ F ≤
      a * (polymerWeight L 0 X * fieldNorm h κ (w X)) ∧
    polymerWeight L 0 Z * zeroFieldNorm t F ≤
      a * (polymerWeight L 0 X * (ENNReal.ofReal K₀ * starExpense h t κ w X)) := by
  intro h t F a
  obtain ⟨hm,hx⟩ := mem_filter.mp hX
  have hZ : X.image (up (L := L)) = Z := (mem_filter.mp hm).2.2
  have hu (x) (h : x ∈ X) : up (L := L) x ∈ Z := hZ ▸ mem_image_of_mem _ h
  by_cases h8 : X.card ≤ 8
  · have hsmall : Z.card ≤ 8 := hZ ▸ card_image_le.trans h8
    obtain ⟨hr,h₁,h₂⟩ := piece_bounds H hk hh hg hd ho hl he hz hsmall hx h8 hu ha hc hv w hf ht hn
    have hw := cover_weight ho hL (by norm_num : (0:ℝ) ≤ 10) hx hZ
    exact ⟨hr,(mul_le_mul_of_nonneg_left h₁ zero_le).trans (low_weight hw).1,
      (mul_le_mul_of_nonneg_left h₂ zero_le).trans (low_weight hw).2⟩
  have h9 : 9 ≤ X.card := by omega
  have hdim : (n:ℝ)*scalingDimension e ≤ 4 := by
    rcases hn with rfl|⟨rfl,_⟩ <;> unfold scalingDimension <;> push_cast <;> linarith
  have hscale : 2*κ*(L:ℝ)^(1-2*scalingDimension e) ≤ κ := by
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
    have h' : (L:ℝ)^(1-2*scalingDimension e) ≤ (1/4:ℝ) := by
      calc
        _ ≤ (L:ℝ)^(-(2/5):ℝ) := Real.rpow_le_rpow_of_exponent_le hL'
          (by unfold scalingDimension; linarith)
        _ ≤ (32:ℝ)^(-(2/5):ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num)
          (by exact_mod_cast hl) (by norm_num)
        _ = _ := by
          rw [show (32:ℝ) = 2^(5:ℝ) by norm_num,← Real.rpow_mul (by norm_num)]
          norm_num [Real.rpow_neg,Real.rpow_two]
    nlinarith
  obtain ⟨hr,h₁,h₂⟩ := H.principal_term hk ha hh ho hd hscale hg hc w hf ht hz hX
  unfold F
  rw [piece_large ho h9]
  exact ⟨hr,(mul_le_mul_of_nonneg_left h₁ zero_le).trans
      (large_weight ho hL hx hZ h9 hdim G _),
    (mul_le_mul_of_nonneg_left h₂ zero_le).trans (large_weight ho hL hx hZ h9 hdim G _)⟩

end
end ConformalPhi4.BMS.Projection
