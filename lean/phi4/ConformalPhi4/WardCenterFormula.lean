import ConformalPhi4.WardCenterUnit

/-! The two central Taylor polynomials as actual activities on layer one. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial FSp
variable {K₁ K₀ Kv CL A κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  (ho : Odd L) (hl : 180 ≤ L) (g m : ℂ) (w : ∀ X, Activity σ hσ X)
  (hw : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (hs : ∀ i, Mirror.Symmetric i (fun X => w X))
local notation "up₀" => up (L := L) Δ₀
local notation "Z₀" => ({up₀} : Finset Blk)
local notation "fX" => fun (X : Finset Blk) => meanMark M.P (w X)
local notation "vX" => fun (X : Finset Blk) => tilde (X := X) (hσ := hσ) L e D.cov g m

def base (y : Blk) (g m : ℂ) (v : ℝ) : RemainderData σ hσ :=
  fun X φ => if X = {y} then Complex.exp (-potential Set.univ g m v φ) else 0

def liftMode (L : ℕ) (e : ℝ) (D : Cov) (g m : ℂ) (j : Mode) : RemainderData σ hσ :=
  let g' : ℂ := ((L:ℝ)^e : ℝ) * g
  let m' : ℂ := ((L:ℝ)^((3+e)/2) : ℝ) * m
  match j with
  | .scalar => base (up (L := L) Δ₀) g' m' (D.Cp 0)
  | .linear => Wick.atom (up (L := L) Δ₀) 0 .linear g' m' (D.Cp 0)
  | .square => Wick.atom (up (L := L) Δ₀) 0 .square g' m' (D.Cp 0)
  | .fourth => Wick.atom (up (L := L) Δ₀) 0 .fourth g' m' (D.Cp 0)

lemma base_layer {y : Blk} (hy : y.lev = 1) (g m : ℂ) (v : ℝ) :
    relabelRemainder L 0 1 (base (hσ := hσ) y g m v) = base (blockAtLayer 0 y) g m v := by
  funext X φ
  by_cases hx : X = {blockAtLayer 0 y}
  · subst X
    have h := Wick.single_poly L (y := blockAtLayer 0 y) (i := 0) rfl
    have he : blockAtLayer 1 (blockAtLayer 0 y) = y := Blk.ext hy.symm rfl
    rw [relabelRemainder,dif_pos h,base,base,if_pos rfl,if_pos ((image_singleton ..).trans
      (congrArg singleton he)),layer_potential]
  · rw [base,if_neg hx,relabelRemainder]
    split_ifs with h
    · have he : X.image (blockAtLayer 1) ≠ {y} := by
        intro he
        exact hx ((image_blockAtLayer_image h.2 1).symm.trans
          (by rw [he,image_singleton]))
      rw [base,if_neg he]
    · rfl

lemma lift_off (hn : Z ≠ Z₀) (j : Mode) :
    liftMode (hσ := hσ) L e D.cov g m j Z = fun _ => 0 := by
  cases j
  · funext φ
    simp [liftMode,base,hn]
  all_goals exact Wick.off hn

def scaledMode (L : ℕ) (e : ℝ) (D : Cov) (g m : ℂ) (j : Mode) : RemainderData σ hσ :=
  (((L:ℝ)^(-scalingDimension e))^j.degree : ℝ) • liftMode L e D g m j

lemma scaled_off (hn : Z ≠ Z₀) (j : Mode) :
    scaledMode (hσ := hσ) L e D.cov g m j Z = fun _ => 0 := by
  rw [scaledMode,Pi.smul_apply,lift_off g m hn]
  funext φ; simp

lemma at_center (φ : Field σ hσ Z₀) :
    let W := fun j => Wick.scaled D g m (Wick.anchor up₀) 0 j φ
    let r := fun j => scaledMode L e D.cov g m j Z₀ φ
    r .scalar = Complex.exp (-coarse L e D.cov g m φ) ∧
    r .linear = W .linear ∧ r .square = W .square ∧ r .fourth = W .fourth := by
  simp only [scaledMode,liftMode,Pi.smul_apply,base,Wick.at_anchor,Mode.degree,pow_zero,
    one_smul,Complex.real_smul]
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma data_eq_single {f g : RemainderData σ hσ}
    (h : ∀ φ, f X φ = g X φ) (h₁ : ∀ Z, Z ≠ X → f Z = fun _ => 0)
    (h₂ : ∀ Z, Z ≠ X → g Z = fun _ => 0) : f = g := by
  funext Z
  by_cases he : Z = X
  · subst Z; exact funext h
  · exact (h₁ Z he).trans (h₂ Z he).symm

include H hk ha hh ho hl hw hs in
theorem center_formula :
    let a (j : Mode) := j.total L (ctAt L e D.cov) (fX) (vX)
    let R := scaledMode (hσ := hσ) L e D.cov g m
    let P₁ := oddPolynomial L e D.cov M.P g m Δ₀ 0 origin_cube true w
    let P₂ := evenPolynomial L e D.cov M.P g m Δ₀ 0 origin_cube w
    row ho e D.cov g m Δ₀ P₁ = a .linear • R .linear ∧
    row ho e D.cov g m Δ₀ P₂ =
      a .scalar • R .scalar + a .square • R .square + a .fourth • R .fourth := by
  intro a R P₁ P₂
  have hrow (φ : Field σ hσ Z₀) :
      row ho e D.cov g m Δ₀ P₁ Z₀ φ = a .linear * R .linear Z₀ φ ∧
      row ho e D.cov g m Δ₀ P₂ Z₀ φ =
        a .scalar * R .scalar Z₀ φ + a .square * R .square Z₀ φ + a .fourth * R .fourth Z₀ φ := by
    have he := center_wick H hk ha hh ho hl g m w hw hs φ
    obtain ⟨h₀,h₁,h₂,h₄⟩ := at_center (D := D) g m φ
    obtain ⟨ha₀,ha₁,ha₂,ha₄⟩ := Mode.totals L (ctAt L e D.cov) (fX) (vX)
    dsimp only at h₀ h₁ h₂ h₄
    simp only [a,R,h₀,h₁,h₂,h₄,ha₀,ha₁,ha₂,ha₄]
    exact he
  refine ⟨data_eq_single (X := Z₀) (fun φ => (hrow φ).1) (fun _ => center_off ho hl P₁ _ _ _ _) ?_,
    data_eq_single (X := Z₀) (fun φ => (hrow φ).2) (fun _ => center_off ho hl P₂ _ _ _ _) ?_⟩
  all_goals
    intro Z hn
    funext φ
    simp only [Pi.add_apply,Pi.smul_apply,R,scaled_off g m hn,smul_zero,add_zero]

end
end ConformalPhi4.BMS.Projection
