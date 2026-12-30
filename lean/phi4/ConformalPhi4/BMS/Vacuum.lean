import ConformalPhi4.BMS.CovarianceBounds
import ConformalPhi4.BMS.ReadoutBound

/-! 真空项。第四幂差只需固定 L 的界；对 α₂、α₄ 的求和另保留小集权重。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Readout
open Flow Flow.FC Tiling Classical
open private scaled_cov_split cov_zero_outside cov_unit from ConformalPhi4.BMS.CovarianceBounds
noncomputable section
set_option maxHeartbeats 1000000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {K₁ K₀ Kᵥ Cₗ A κ κ' c cmin γK ε d p δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

def sectionCost (L : ℕ) (K₁ : ℝ) (j : ℕ) :=
  (((L:ℝ)^2*K₁ + K₁)^j + K₁^j) * volume.real (Metric.closedBall (0:E3) 1)

theorem sectionCost_nonneg (h₁ : 0 < K₁) (L j : ℕ) : 0 ≤ sectionCost L K₁ j := by
  unfold sectionCost
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

theorem section_bound (hl : 1 ≤ L) (he : 0 < ε) (h₁ : 0 < K₁)
    (M : FluctuationLaw D) (j : ℕ) (W : Finset Blk) (x : E3) :
    ‖covarianceSection L (scalingDimension ε) D.cov j W x‖ ≤ sectionCost L K₁ j := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  let k := covariancePower L (scalingDimension ε) D.cov j
  refine (covarianceSection_bound D hl j W x).trans ?_
  have hb (y : E3) : ‖k y‖ ≤ ((L:ℝ)^2*K₁ + K₁)^j + K₁^j := by
    rcases lt_or_ge (euclideanLength y) 1 with hy|hy
    · have hc := (cov_unit D hy.le).2
      have hg : |(D.Γ : E3 → ℝ) ((L:ℝ) • y)| ≤ K₁ := by
        simpa only [sub_zero] using (M.kernel_bound ((L:ℝ) • y) 0).trans D.gammaOrigin
      have hs : (L:ℝ)^((3-ε)/2) ≤ (L:ℝ)^2 :=
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith : (3-ε)/2 ≤ 2)).trans_eq (Real.rpow_two _)
      unfold k covariancePower
      rw [scaled_cov_split D hl,Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        refine (abs_add_le _ _).trans (add_le_add ?_ hc)
        rw [abs_mul,abs_of_nonneg (by positivity)]
        exact mul_le_mul hs hg (abs_nonneg _) (sq_nonneg _)
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hc _
    · rw [show k y = 0 from cov_zero_outside D hl j hy,norm_zero]
      positivity
  have hs : ∀ y : E3, y ∉ Metric.closedBall 0 1 → ‖k y‖ = 0 := by
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
    rw [show k y = 0 from covariancePower_zero_of_norm D hl j hy.le,norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    (fun y _ => by rw [norm_norm]; exact hb y)

def count : ℝ := ((2 ^ (2*14+1)^3 : ℕ) : ℝ)

lemma count_nonneg : 0 ≤ count := Nat.cast_nonneg _

lemma sm_count (hl : 1 ≤ L) (l : Blk) : ((sm L l).card : ℝ) ≤ count := by
  refine Nat.cast_le.mpr (card_small_le hl (i := l.lev) (x := l) ?_)
  intro W hw
  obtain ⟨hp,h8,hy⟩ := (mem_sm_iff hl).mp hw
  exact ⟨hp.1,h8,hp.2,hy⟩

attribute [local irreducible] count

lemma sm_sum (hl : 1 ≤ L) (l : Blk) {f : Finset Blk → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ W ∈ sm L l, ‖f W‖ ≤ a) :
    ‖∑ W ∈ sm L l, f W‖ ≤ count * a := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sm_count hl l) ha

def vacuumPrice (L : ℕ) (K₁ R : ℝ) :=
  12 * 3^2 * count * sectionCost L K₁ 4 +
  ((2*(L:ℝ)+1)^3 * (count * (1 + K₁ + 3*K₁^2)*R))

lemma vacuumPrice_nonneg (h₁ : 0 < K₁) (hR : 0 < A) (L : ℕ) :
    0 ≤ vacuumPrice L K₁ A := by
  have := count_nonneg
  have := sectionCost_nonneg h₁ L 4
  unfold vacuumPrice
  positivity

lemma vacuum (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) 1) (h₁ : 0 < K₁)
    (M : FluctuationLaw D) (hd : 0 < d) (u : StepInput σ hσ)
    (hg : ‖(((L:ℝ)^ε:ℝ) * u.g : ℂ)‖ ≤ 3*d)
    {R : ℝ} (hR : 0 < R)
    (hu : ∀ X, IsPoly L 0 X → X.card ≤ 8 →
      let a := stepRCoef L ε D.cov M.P u X
      ‖a 0‖ ≤ R*d^2 ∧ ‖a 1‖ ≤ R*d^2 ∧ ‖a 5‖ ≤ R*d^2)
    (l : Blk) (hl : l.lev = 1) :
    ‖∑ W ∈ sm L l, stepF₀ L ε D.cov M.P u W l‖ ≤ vacuumPrice L K₁ R * d^2 := by
  let b := (L:ℝ)^(-(2 * scalingDimension ε)) * (D.Cp : E3 → ℝ) 0
  have hb : |b| ≤ K₁ := by
    unfold b
    rw [show -(2 * scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
    exact (local_variances ho.pos he D le_rfl).2.1
  let a := stepRCoef L ε D.cov M.P u
  let gL : ℂ := ((L:ℝ)^ε : ℝ) * u.g
  let J := fun W => ∫ y in cb l, covarianceSection L (scalingDimension ε) D.cov 4 W y
  have hs := sectionCost_nonneg h₁ L 4
  have hc := count_nonneg
  have hq : ‖∑ W ∈ sm L l, 12 * gL^2 * (J W : ℂ)‖ ≤
      count*(12*(3*d)^2*sectionCost L K₁ 4) := by
    refine sm_sum ho.pos l (by positivity) fun W _ => ?_
    have hi : ‖J W‖ ≤ sectionCost L K₁ 4 := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cb l)
        (by simp [cb_vol]) (fun y _ => section_bound ho.pos he.1 h₁ M 4 W y)
      simpa only [J,measureReal_def,cb_vol,ENNReal.toReal_one,mul_one] using h
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real]
    norm_num
    rw [Real.norm_eq_abs] at hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2)
      (by norm_num)) hi (abs_nonneg _) (by positivity)
  let w := fun X => wickConstant b (a X)
  have hw (x : Blk) (hx : x ∈ kids L {l}) :
      ‖∑ X ∈ sm L x, w X‖ ≤ count*((1 + K₁ + 3*K₁^2)*(R*d^2)) := by
    have hxl : x.lev = 0 := by
      have h := congrArg Blk.lev ((Bulk.kids_one ho hl).mp hx)
      simp only [up,hl] at h
      omega
    refine sm_sum ho.pos x (by positivity) fun X hX => ?_
    obtain ⟨hp,h8,_⟩ := (mem_sm_iff ho.pos).mp hX
    rw [hxl] at hp
    obtain ⟨h₄,h₂,h₀⟩ := hu X hp h8
    unfold w wickConstant
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    calc
      _ ≤ R*d^2 + K₁*(R*d^2) + 3*K₁^2*(R*d^2) := by
        have hb₂ : b^2 ≤ K₁^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
        gcongr ?_ + ?_ * ?_ + 3 * ?_ * ?_
      _ = _ := by ring
  have hs' := (norm_sum_le _ _).trans (sum_le_sum hw)
  rw [sum_const,nsmul_eq_mul] at hs'
  have hk : ((kids L {l}).card:ℝ) ≤ (2*(L:ℝ)+1)^3 := by
    exact_mod_cast (show (kids L {l}).card ≤ (2*L+1)^3 by simpa using
      (card_kids_le (L := L) {l}))
  have hv := hs'.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  unfold stepF₀ extractF₀
  rw [sum_add_distrib,sum_closed_extraction ho hl (fun X _ => w X)]
  refine (norm_add_le _ _).trans ((add_le_add hq hv).trans_eq ?_)
  unfold vacuumPrice
  ring

end
end ConformalPhi4.BMS.Order.Readout
