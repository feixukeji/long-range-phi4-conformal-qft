import ConformalPhi4.Limit.Root
import ConformalPhi4.WardDistance

/-! 从单洞的带根界到可积的空间权。中心聚合物的直径损失由 L⁵ 权吸收。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {i : ℕ}

def spaceWeight (z : E3) := (2:ℝ)^(-‖z‖)

lemma spaceWeight_pos (z : E3) : 0 < spaceWeight z := by unfold spaceWeight; positivity

def rootGap (X : Finset Blk) (z : E3) := max 0 (‖z‖ - 2*X.card - 3)

lemma root_gap {L : ℕ} (hL : 1 ≤ L) (hx : IsPoly L 0 X) (ho : origin 0 ∈ X) (z : E3) :
    Gap X (rootRegion (euclid z)) (rootGap X z) := by
  by_cases h : ‖z‖ - 2*X.card - 3 ≤ 0
  · exact Or.inl (max_eq_left h)
  rw [rootGap,max_eq_right (not_le.mp h).le]
  refine Or.inr ⟨(not_le.mp h).le,fun x hx' y hy => ?_⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  by_contra! he
  have hu : ‖z‖ ≤ ‖z‖ - 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by have := Nat.cast_nonneg (α := ℝ) X.card; linarith)).mpr
      fun k => ?_
    have h1 : |(x.pos k : ℝ)| ≤ 2 * X.card := by
      simpa only [show (origin 0).pos k = 0 by rfl,Int.cast_zero,sub_zero] using
        polymer_diameter hL hx hx' ho k
    have h2 : |z k - (nearest (euclid z) k : ℝ)| ≤ 1/2 := nearest_bound (euclid z) k
    have h3 : |(a k:ℝ) - nearest (euclid z) k| ≤ 1 := by exact_mod_cast mem_box.mp ha k
    have h4 : |(x.pos k : ℝ) - a k| < ‖z‖ - 2*X.card - 3 + 1 := he k
    rw [Real.norm_eq_abs,abs_le]
    rw [abs_le] at h1 h2 h3
    rw [abs_lt] at h4
    constructor <;> linarith
  linarith

lemma gap_cost (X : Finset Blk) (z : E3) :
    2^X.card * (2:ℝ)^(-rootGap X z) ≤ 8 * spaceWeight z * 8^X.card := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (neg_le_neg (show ‖z‖ - 2*X.card - 3 ≤ rootGap X z from le_max_right _ _))
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_two X.card)).trans_eq ?_
  have he : (8:ℝ)^X.card = (2:ℝ)^(3*(X.card:ℝ)) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    norm_num
  rw [he,show (8:ℝ) = (2:ℝ)^(3:ℝ) by norm_num,spaceWeight,← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1; ring

lemma root_restrict (D : DCutoff) (z : E3) {σ : ℕ} {hσ : 2 ≤ σ} (hx : Layer X)
    {d : ℝ} (hd : Gap X (rootRegion (euclid z)) d) :
    directionNorm σ hσ X ((2:ℝ)^d • restrictSmooth σ hσ X (rootDir D (euclid z))) ≤ 1 := by
  rw [map_smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  by_cases h : d = 0
  · rw [h,Real.rpow_zero,one_mul]
    exact directionNorm_restrict_le _ zero_le_one (fun x h => (root_direction D _ x (hx x h)).trans
      (by split <;> norm_num))
  have he (x) (hy : x ∈ X) : x ∉ rootRegion (euclid z) := by
    intro hn
    obtain ⟨h1,h2⟩ := hd.resolve_left h
    obtain ⟨k,hk⟩ := h2 x hy x hn
    rw [sub_self,abs_zero] at hk; linarith
  have ht : directionNorm σ hσ X (restrictSmooth σ hσ X (rootDir D (euclid z))) ≤ 0 :=
    directionNorm_restrict_le _ le_rfl (fun x hy => by
      simpa only [if_neg (he x hy)] using root_direction D (euclid z) x (hx x hy))
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans zero_le_one

def rootActivity (A : D.Dynamics P ε) (w : Data A) (z : E3) (j : ℕ) (X : Finset Blk) :=
  iteratedFDeriv ℝ j (w X) 0 (fun _ => restrictSmooth A.S.rg.σ A.S.rg.hσ X (rootDir D (euclid z)))

def derivativeCost (A : D.Dynamics P ε) (j : ℕ) := (A.S.rg.h^j / (j.factorial:ℝ))⁻¹

lemma derivativeCost_nn (A : D.Dynamics P ε) (j : ℕ) : 0 ≤ derivativeCost A j := by
  have := h_positive A
  unfold derivativeCost; positivity

theorem rootActivity_bound (w : Data A) {B : ℝ} (hb : 0 ≤ B)
    (hi : fieldJet A.S.rg.h (w X) 0 ≤ ENNReal.ofReal B) (z : E3) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 9)
    (hx : IsPoly P.L 0 X) (ho : origin 0 ∈ X) :
    ‖rootActivity A w z j X‖ ≤ (2:ℝ)^(-rootGap X z) * (derivativeCost A j * B) := by
  let d := rootGap X z
  let v := restrictSmooth A.S.rg.σ A.S.rg.hσ X (rootDir D (euclid z))
  have hd := root_restrict D z (σ := A.S.rg.σ) (hσ := A.S.rg.hσ) hx.2 (root_gap P.odd.pos hx ho z)
  have ht := (sharp_eval_le (iteratedFDeriv ℝ j (w X) 0) (fun _ => (2:ℝ)^d • v)
    (fun _ => hd)).trans (sharp_le_of_fieldJet (h_positive A) hi hj')
  have hp : 0 ≤ derivativeCost A j * B :=
    mul_nonneg (derivativeCost_nn _ _) hb
  have hm := (ENNReal.ofReal_le_ofReal_iff hp).mp ht
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => (2:ℝ)^d) (fun _ => v),prod_const,
    card_univ,Fintype.card_fin,norm_smul,Real.norm_of_nonneg (by positivity)] at hm
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),le_inv_mul_iff₀ (by positivity)]
  have h1 : 1 ≤ (2:ℝ)^d := Real.one_le_rpow (by norm_num) (le_max_left ..)
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (Nat.ne_of_gt hj)) (norm_nonneg _)).trans hm

end
end ConformalPhi4.Limit
