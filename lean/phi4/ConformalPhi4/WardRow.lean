import ConformalPhi4.WardProjectionSum

/-! A shared estimate for the nonconstant rows. Only small inputs need
a polynomial. The ninth derivative is paid by the enlarged radius. -/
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
variable {g m : ℂ} {y : Blk} {b : ℝ≥0∞} {r : ℝ}
  (ha : 0 ≤ fluctuationStrength L e κ')
  (hc : InCouplingRange A gbar (1/6) g m)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (P : RemainderData σ hσ)

def removed (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ) (P : RemainderData σ hσ)
    (Z X : Finset Blk) (φ : Field σ hσ Z) :=
  if X.card ≤ 8 then
    if h : ∀ x ∈ X, up (L := L) x ∈ Z then
      P X (shrinkField ho (scalingDimension e) h φ) * Complex.exp (-coarse L e D g m φ)
    else 0
  else 0

def row (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ) (y : Blk) (P : RemainderData σ hσ) :
    RemainderData σ hσ := fun Z φ =>
  if IsPoly L 1 Z then ∑ X ∈ legalFibre L y Z, removed ho e D g m P Z X φ else 0

def remPiece (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (w : ∀ X, Activity σ hσ X) (P : RemainderData σ hσ) (Z X : Finset Blk) (φ : Field σ hσ Z) :=
  principalTerm ho e D μ g m w Z X φ - removed ho e D g m P Z X φ

def remFine (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (w : ∀ X, Activity σ hσ X) (P : RemainderData σ hσ) (X : Finset Blk) (φ : Field σ hσ X) :=
  meanMark μ (w X) φ - P X φ * Complex.exp (-tilde L e D g m φ)

include hz h8 in
lemma remPiece_eq : remPiece ho e D.cov M.P g m w P Z X = fun φ =>
    remFine L e D.cov M.P g m w P X (shrinkField ho (scalingDimension e) hu φ) *
      uncovered L e D.cov g m X φ := by
  funext φ
  rw [remPiece,principalTerm,dif_pos hu,removed,if_pos h8,dif_pos hu,remFine,sub_mul,mul_assoc,
    tilde_join ho hz hu]

/-- Local estimates, before multiplying by the uncovered weight. -/
def Fits (ho : Odd L) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (e h t κ : ℝ) (a z : ℝ≥0∞) (r : ℝ) (J : Field σ hσ X → ℂ) : Prop :=
  Regular J ∧ (∀ φ, fieldJet h J φ ≤ a * ENNReal.ofReal (largeReg (2*κ) φ)) ∧
  zeroFieldNorm h (fun φ => J (shrinkField ho (scalingDimension e) hu φ)) ≤ ENNReal.ofReal r * a ∧
  zeroFieldNorm t (fun φ => J (shrinkField ho (scalingDimension e) hu φ)) ≤ ENNReal.ofReal r * z

def RowBounds (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (w : ∀ X, Activity σ hσ X) (P : RemainderData σ hσ) (y : Blk) (h t κ K₀ : ℝ)
    (b : ℝ≥0∞) (r : ℝ) : Prop :=
  ∀ Z, IsPoly L 1 Z → ∀ X, IsPoly L 0 X → y ∈ X → X.card ≤ 8 →
    X.image (up (L := L)) = Z → ∀ hu : ∀ x ∈ X, up (L := L) x ∈ Z,
      Fits ho hu e h t κ (b * (2^X.card * fieldNorm h κ (w X)))
        (b * (2^X.card * (ENNReal.ofReal K₀ * starExpense h t κ w X))) r
        (remFine L e D μ g m w P X)

lemma cost_small {a b u w W : ℝ≥0∞} {N M : ℕ}
    (hc : W * (2^N * 2^M) ≤ ENNReal.ofReal ((4096:ℝ)^8)*w) :
    W * (ENNReal.ofReal G * 2^M * (2 * a * (u * (2^N * b)))) ≤
      (loss G*a*u) * (w*b) ∧
    W * (a * (u * (2^N * b)) * 2^M) ≤ (loss G*a*u) * (w*b) := by
  have hx (z : ℝ≥0∞) : u * (2^N * z) ≤ matchCost * (2^N * (u*z)) := by
    rw [mul_left_comm u]
    exact le_mul_of_one_le_left zero_le (show 1 ≤ matchCost from le_self_add)
  obtain ⟨h₁,h₂⟩ := low_weight (a := a) (b := u*b) (G := G) hc
  rw [show loss G*a*u*(w*b) = loss G*a*(w*(u*b)) by ac_rfl]
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx b) zero_le) zero_le) zero_le) h₁
  · exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hx b) zero_le) zero_le) zero_le) h₂

variable (hL : (4096:ℝ)^9 ≤ L) (hb : 1 ≤ b) (hbf : b ≠ ⊤)
  (hr : ((L:ℝ)^(-scalingDimension e))^9 ≤ r) (hr' : (L:ℝ)^(-(4:ℝ)) ≤ r)
  (hrow : RowBounds ho e D.cov M.P g m w P y (activityRadius c gbar)
    (referenceRadius L e) κ K₀ b r)

include H hk hh hg hd ho hl he hz ha hc hf ht hL hb hbf hr hr' hrow in
theorem row_piece (hX : X ∈ legalFibre L y Z) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := remPiece ho e D.cov M.P g m w P Z X
    let a := loss G * ENNReal.ofReal r * b
    Regular F ∧
    polymerWeight L 0 Z * fieldNorm h κ F ≤
      a * (polymerWeight L 0 X * fieldNorm h κ (w X)) ∧
    polymerWeight L 0 Z * zeroFieldNorm t F ≤
      a * (polymerWeight L 0 X * (ENNReal.ofReal K₀ * starExpense h t κ w X)) := by
  intro h t F a
  obtain ⟨hm,hx⟩ := mem_filter.mp hX
  obtain ⟨_,hy,hZ⟩ := mem_filter.mp hm
  have hu (x) (h : x ∈ X) : up (L := L) x ∈ Z := hZ ▸ mem_image_of_mem _ h
  by_cases h8 : X.card ≤ 8
  · have hsmall : Z.card ≤ 8 := hZ ▸ card_image_le.trans h8
    obtain ⟨hJ,hF,h₀,h₁⟩ := hrow Z hz X hx hy h8 hZ hu
    have hm := (region_meas Z).diff (scaled_meas ho.pos X)
    have hV := (H.stability _ _ hz.2 _ hm Set.sdiff_subset _ _ hc).2.2
    obtain ⟨hu₀,hu₁⟩ := H.uncovered_bounds hk ha ho hg hc hz X
    have ht₀ : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hp : b * (2^X.card * fieldNorm h κ (w X)) ≠ ⊤ :=
      ENNReal.mul_ne_top hbf (ENNReal.mul_ne_top (by finiteness)
        (ne_top_of_le_ne_top hf (le_polymerNorm ho.pos le_rfl hx _)))
    have h₂ := taylor_field_of_low H hk hh hg hd ho hl he hz hsmall hx h8 hu hJ hr hp h₀ hF
      (nonneg_G H hz hsmall) hu₀ hV
    have h₃ := (fieldJet_mul_le (hJ.shrink ho hu _ hd) hu₀ ht₀ 0).trans
      (mul_le_mul h₁ (hu₁ 0).2 zero_le zero_le)
    have hw := cover_weight ho hL (by norm_num : (0:ℝ) ≤ 10) hx hZ
    unfold F
    rw [remPiece_eq ho hz h8 hu]
    exact ⟨(hJ.shrink ho hu _ hd).mul hu₀,
      (mul_le_mul_of_nonneg_left h₂ zero_le).trans (cost_small hw).1,
      (mul_le_mul_of_nonneg_left h₃ zero_le).trans (cost_small hw).2⟩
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
  have hl' (q : ℝ≥0∞) : polymerWeight L 0 Z * ((2^X.card * 2^Z.card)*q) ≤
      a * (polymerWeight L 0 X * q) := by
    have h := large_weight ho hL hx hZ (by omega) (by norm_num : ((1:ℕ):ℝ)*4 ≤ 4) G q
    rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hr') zero_le).trans
        (le_mul_of_one_le_right zero_le hb)) zero_le)
  obtain ⟨hR,h₁,h₂⟩ := H.principal_term hk ha hh ho hd hscale hg hc w hf ht hz hX
  have hfe : F = principalTerm ho e D.cov M.P g m w Z X := by
    funext φ; simp [F,remPiece,removed,h8]
  rw [hfe]
  exact ⟨hR,(mul_le_mul_of_nonneg_left h₁ zero_le).trans (hl' _),
    (mul_le_mul_of_nonneg_left h₂ zero_le).trans (hl' _)⟩


include H hk hh hg hd ho hl he ha hc hf ht hL hb hbf hr hr' hrow in
theorem sum_row {u : StepInput σ hσ} {K : ∀ X, Activity σ hσ X}
    (T : StepLine M ho u K w y) (h₁ : u.g = g) (h₂ : u.m = m)
    (hs : SupportedOnPolymers L 0 (fun X => w X)) (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := loss G * ENNReal.ofReal r * b
    let f := globalFieldNorm L 0 0 h κ (fun X => w X)
    let v := T.bare - row ho e D.cov g m y P
    globalFieldNorm L 1 0 h κ v ≤ a * f ∧
    globalZeroNorm L 1 0 t v ≤ a * ENNReal.ofReal K₀ *
      (globalZeroNorm L 0 0 t (fun X => w X) + ENNReal.ofReal ((t/h)^9) * f) := by
  intro h t a f v
  have heq (Z) (hz : IsPoly L 1 Z) : v Z = fun φ =>
      ∑ X ∈ legalFibre L y Z, remPiece ho e D.cov M.P g m w P Z X φ := by
    funext φ
    simp only [v,Pi.sub_apply,T.bare_eq_principal hs hy hz,h₁,h₂,row,if_pos hz,
      principalMap,remPiece,sum_sub_distrib]
  have hF (Z) (hz : IsPoly L 1 Z) (X) (hX : X ∈ legalFibre L y Z) :=
    row_piece H hk hh hg hd ho hl he hz ha hc w hf ht P hL hb hbf hr hr' hrow hX
  refine ⟨weighted_sum h (some κ) (fun X => fieldNorm h κ (w X)) heq
    (fun Z hz X hx => ⟨(hF Z hz X hx).1,(hF Z hz X hx).2.1⟩),?_⟩
  refine (weighted_sum (a := a) t none (fun X => ENNReal.ofReal K₀ * starExpense h t κ w X)
    heq (fun Z hz X hx => ⟨(hF Z hz X hx).1,(hF Z hz X hx).2.2⟩)).trans ?_
  rw [polymerNorm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (polymerNorm_add_le L 0 0 (fun X => zeroFieldNorm t (w X))
    (fun X => ENNReal.ofReal ((t/h)^9) * fieldNorm h κ (w X))).trans_eq (by
      rw [polymerNorm_mul]; rfl)

end
end ConformalPhi4.BMS.Projection
