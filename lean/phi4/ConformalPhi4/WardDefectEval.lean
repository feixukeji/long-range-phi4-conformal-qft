import ConformalPhi4.WardDefectCenter

/-! Evaluation of the complete bare mark on smooth fields.
The half-open blocks partition the support of the shell. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open Wick
variable {X : Finset Blk}
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

lemma shell_in_box (D : DCutoff) {z : E3} (hz : (D.shell : E3 → ℝ) z ≠ 0) :
    z ∈ blockRegion (blocks 1) := by
  have h : ‖euclid z‖ < 1 := lt_of_not_ge fun hn => hz ((D.shell_eq _).trans (D.u_support _ hn))
  refine Set.mem_iUnion.mpr ⟨Blk.mk 0 (nearest (euclid z)),Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
  · apply mem_blocks.mpr
    intro i
    have hh : |z i| < 1 := (show |z i| ≤ ‖euclid z‖ from PiLp.norm_apply_le (euclid z) i).trans_lt h
    change |⌊z i + 1/2⌋| ≤ (1:ℤ)
    have ha : (⌊z i + 1/2⌋:ℤ) < 2 := Int.floor_lt.mpr (by push_cast; linarith [abs_lt.mp hh])
    have hb : (-1:ℤ) ≤ ⌊z i + 1/2⌋ := Int.le_floor.mpr (by push_cast; linarith [abs_lt.mp hh])
    rw [abs_le]; omega
  intro i
  change (⌊z i + 1/2⌋:ℤ) - (1:ℝ)/2 ≤ z i ∧ z i < (⌊z i + 1/2⌋:ℤ) + (1:ℝ)/2
  constructor <;> linarith [Int.floor_le (z i + 1/2),Int.lt_floor_add_one (z i + 1/2)]

lemma shell_blocks (D : DCutoff) {f : E3 → ℝ} (hf : Continuous f) :
    ∑ y ∈ blocks 1, ∫ z in cb y, (D.shell : E3 → ℝ) z * f z =
      ∫ z, (D.shell : E3 → ℝ) z * f z := by
  have hi : Integrable (fun z => (D.shell : E3 → ℝ) z * f z) :=
    ((sm_cont D.shell).mul hf).integrable_of_hasCompactSupport (D.shell_compact.mul_right)
  rw [← integral_biUnion_finset _ (fun x _ => cb_meas x) (FSp.cb_disj (blocks_layer 1))
    (fun _ _ => hi.integrableOn)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [show (D.shell : E3 → ℝ) z = 0 from by_contra fun h => hz (shell_in_box D h),zero_mul]

def bareRead (A : D.Dynamics P ε) (g m : ℝ) (φ : Sm) : Data A →ₗ[ℝ] ℂ where
  toFun k := ∑ X ∈ (blocks 1).powerset,
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ X φ
    k X ψ * Complex.exp (potentialAt A g m 0 X ψ)
  map_add' u v := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]

lemma origin_one : Δ₀ ∈ blocks 1 := mem_blocks.mpr fun _ => by simp [Δ₀]

lemma two_subset (hy : y ∈ blocks 1) : ({Δ₀,y} : Finset Blk) ⊆ blocks 1 :=
  insert_subset origin_one (singleton_subset_iff.mpr hy)

lemma read_average (A : D.Dynamics P ε) (g m : ℝ) (φ : Sm) (hy : y ∈ blocks 1) :
    bareRead A g m φ (averageDataAt A g m y) =
    ((Ward1.v1 g m (variance₀ A) ((φ:E3 → ℝ) 0) *
      ∫ z in cb y, (D.shell : E3 → ℝ) z * Ward1.v1 g m (variance₀ A) ((φ:E3 → ℝ) z) : ℝ) : ℂ) := by
  rw [bareRead,LinearMap.coe_mk,AddHom.coe_mk,sum_eq_single_of_mem {Δ₀,y} (mem_powerset.mpr (two_subset hy))]
  · dsimp only
    rw [averageDataAt,pin_self,densityMark,mul_assoc,← Complex.exp_add,neg_add_cancel,
      Complex.exp_zero,mul_one,averagePoly,avgSlope_smooth,
      slope_smooth _ _ _ _ _ origin_cube,Complex.ofReal_mul]
    rfl
  intro Y _ hY
  rw [averageDataAt,pin_off _ hY,zero_mul]

lemma read_even (A : D.Dynamics P ε) (g m : ℝ) (φ : Sm) :
    bareRead A g m φ (evenData A g m Δ₀ 0) =
      (Ward1.NN (scalingDimension ε) g m (variance₀ A) ((φ:E3 → ℝ) 0) : ℂ) := by
  rw [bareRead,LinearMap.coe_mk,AddHom.coe_mk,
    sum_eq_single_of_mem {Δ₀} (mem_powerset.mpr (singleton_subset_iff.mpr origin_one))]
  · exact even_eval A g m _ origin_cube φ
  intro Y _ hY
  simp only [evenData,wickData,Pi.add_apply,Pi.smul_apply,Wick.off hY,smul_zero,add_zero,zero_mul]

def defectField (D : DCutoff) (Δ g m c : ℝ) (φ : Sm) :=
  Ward1.NN Δ g m c ((φ:E3 → ℝ) 0) + 1/2 * (Ward1.v1 g m c ((φ:E3 → ℝ) 0) *
    ∫ z, (D.shell : E3 → ℝ) z * Ward1.v1 g m c ((φ:E3 → ℝ) z))

theorem read_defect (A : D.Dynamics P ε) (g m : ℝ) (φ : Sm) :
    bareRead A g m φ (defectMark A g m) =
      (defectField D (scalingDimension ε) g m (variance₀ A) φ : ℂ) := by
  have h := shell_blocks D ((Ward1.v1_cont g m (variance₀ A)).comp (sm_cont φ))
  simp only [Function.comp_apply] at h
  rw [defectMark,map_add,read_even,map_smul,averageSum,map_sum,defectField,← h,mul_sum,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,Complex.real_smul]
  exact congrArg (_ + ·) (congrArg (_ * ·) (sum_congr rfl fun _ hy => read_average A g m φ hy))

theorem defect_support (A : D.Dynamics P ε) (g m : ℝ) (hX : ¬ X ⊆ blocks 1) :
    defectMark A g m X = fun _ => 0 := by
  have h : X ≠ {Δ₀} := by rintro rfl; exact hX (singleton_subset_iff.mpr origin_one)
  have he : averageSum A g m X = 0 := by
    rw [averageSum,Finset.sum_apply]
    exact sum_eq_zero fun y hy => pin_off _ (show X ≠ {Δ₀,y} from fun h => hX (h.symm ▸ two_subset hy))
  funext φ
  simp [defectMark,evenData,he,wickData,Wick.off h]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
