import ConformalPhi4.WardBulkQ

/-! A uniform bound on the differentiated background and the share
at each block. The remainder direction uses the mixed norm at weight zero. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open BMS.Wick Volume EndPoint FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
variable {X : Finset Blk} {y : Blk} {n : ℕ} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def share (A : D.Dynamics P ε) (y : Blk) (v : Data A) : Data A :=
  fun X φ => if y ∈ X then ((X.card:ℝ)⁻¹ : ℝ) • v X φ else 0

lemma dotR_regular (A : D.Dynamics P ε) (x : A.Tangent) (X : Finset Blk) :
    Regular ((dotR A x).val X) := by
  have hr := A.S.rg.rem_class (dotR A x)
  by_cases hX : IsPoly P.L 0 X
  · exact hr.regular X hX
  rw [show (dotR A x).val X = fun _ => 0 from funext (hr.support _ hX)]
  exact Regular.const _

lemma dotK_support (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) :
    SupportedOnPolymers P.L 0 (dotK A g m n x) := by
  intro Y hY φ
  rw [dotK,Pi.add_apply,Pi.add_apply,dotQ_off _ _ _ _ _ (.inl hY),
    (A.S.rg.rem_class (dotR A x)).support Y hY,zero_add]

lemma dotK_real (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) :
    RealData (dotK A g m n x) := by
  intro Y φ
  rw [dotK,Pi.add_apply,Pi.add_apply,map_add,dotQ_real A g m n x,
    Complex.conj_eq_iff_im.mpr ((A.S.rg.rem_class (dotR A x)).real Y φ)]

include H in
lemma Critical.dotK_regular (n : ℕ) (x : A.Tangent) (X : Finset Blk) :
    Regular (dotK A g m n x X) := (H.dotQ_regular n x X).add (dotR_regular A x X)

def dotKPrice (A : D.Dynamics P ε) :=
  qPrice P (P.CL*(D.center P.L ε)^(1/2:ℝ)) + A.S.rg.r/ε^2

lemma dotKPrice_pos (A : D.Dynamics P ε) : 0 < dotKPrice A := by
  have := A.S.rg.rp
  have := P.Cp
  have := A.S.pos
  have := A.S.small.range.1
  unfold dotKPrice qPrice; positivity

include hx in
lemma dotR_large :
    Volume.large A 0 0 P.κ (dotR A x).val ≤ ENNReal.ofReal (A.S.rg.r/ε^2) := by
  have hp := A.S.small.range.1
  have hn : ‖dotR A x‖ ≤ A.S.rg.r := by
    unfold dotR
    erw [norm_smul,Real.norm_of_nonneg A.S.rg.rp.le]
    exact mul_le_of_le_one_right A.S.rg.rp.le ((norm_snd_le x.2).trans
      ((norm_snd_le x).trans (hx.trans (by norm_num))))
  have h := ENNReal.ofReal_le_ofReal hn
  rw [A.S.rg.norm_rem] at h
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),mul_comm]
  exact (le_max_left _ _).trans h

include H he hx in
theorem Critical.dotK_large (n : ℕ) :
    Volume.large A 0 0 P.κ (dotK A g m n x) ≤ ENNReal.ofReal (dotKPrice A) := by
  have := A.S.rg.rp
  have := P.Cp
  have := A.S.pos
  have := A.S.small.range.1
  rw [dotKPrice,ENNReal.ofReal_add (by unfold qPrice; positivity) (by positivity)]
  refine le_trans ?_ (add_le_add (H.dotQ_large he hx n) (dotR_large hx))
  unfold Volume.large globalFieldNorm
  refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
  intro Y _
  obtain ⟨q,hq⟩ := H.dotQ_regular n x Y
  obtain ⟨r,hr⟩ := dotR_regular A x Y
  simp only [dotK,Pi.add_apply,← hq,← hr]
  exact fieldNorm_add_le _ _ q r

lemma share_real {v : Data A} (hv : RealData v) (y : Blk) : RealData (share A y v) := by
  intro Y φ
  unfold share
  split <;> simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,hv Y φ,map_zero]

lemma share_large {v : Data A} (hv : ∀ X, Regular (v X)) (y : Blk) :
    Volume.large A 0 0 P.κ (share A y v) ≤ Volume.large A 0 0 P.κ v := by
  unfold Volume.large globalFieldNorm
  refine polymerNorm_mono_poly fun Y hY => ?_
  by_cases hy : y ∈ Y
  · obtain ⟨k,hk⟩ := hv Y
    have hn : 1 ≤ (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY.1.1
    have ht : ‖(Y.card:ℝ)⁻¹‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hn
    rw [show share A y v Y = fun φ => ((Y.card:ℝ)⁻¹ : ℝ) • v Y φ from funext fun _ => if_pos hy,← hk]
    exact (fieldNorm_smul_le _ _ (Y.card:ℝ)⁻¹ k).trans
      (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr ht))
  rw [show share A y v Y = fun _ => 0 from funext fun _ => if_neg hy]
  simp [fieldNorm]

lemma share_supported {v : Data A} (hs : SupportedOnPolymers P.L 0 v)
    (hv : ∀ X, Regular (v X)) (y : Blk) : AtMark A 0 {y} (share A y v) := by
  refine ⟨fun X hn φ => by simp [share,hs _ hn],fun X hn φ => if_neg (mt singleton_subset_iff.mpr hn),?_⟩
  intro X
  by_cases hy : y ∈ X
  · have hh := (Regular.const (((X.card:ℝ)⁻¹:ℝ):ℂ)).mul (hv X)
    rw [show share A y v X = fun φ => ((X.card:ℝ)⁻¹ : ℝ) • v X φ from funext fun _ => if_pos hy]
    exact hh
  simp only [show share A y v X = fun _ => 0 from funext fun _ => if_neg hy]
  exact Regular.const _

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
