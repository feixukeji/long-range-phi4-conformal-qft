import ConformalPhi4.WardActivityPull
import ConformalPhi4.WeakTranslation
import ConformalPhi4.Frame97

/-! First and second trace coordinates satisfy the distributional
differentiation identities in the open cube. -/
open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution InnerProductSpace ENNReal
namespace ConformalPhi4.BMS.Spatial
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (φ : Field σ hσ X) (x : X)

abbrev Low := {a // a ∈ mi 2}
def first (i : Fin 3) : Low := ⟨Pi.single i 1,mem_mi.mpr (by fin_cases i <;> simp)⟩
def second (i j : Fin 3) : Low :=
  ⟨Pi.single i 1 + Pi.single j 1,mem_mi.mpr (by fin_cases i <;> fin_cases j <;> simp)⟩

def loc (a : Low) := (cb x.val).indicator (fieldTrace φ x a)

theorem loc_int (a : Low) : Integrable (loc φ x a) volume := by
  apply (integrable_indicator_iff (cb_meas _)).mpr
  exact (((fieldHasTraces φ).1 x a).1.integrableOn_compact (cube_compact _)).mono_set cb_sub_cube

theorem loc_cont (a : Low) {z : E3} (hz : z ∈ cubeInterior x.val) : ContinuousAt (loc φ x a) z := by
  have hu := (cubeInterior_open _).mem_nhds hz
  have hc := ((fieldHasTraces φ).1 x a).1.continuousAt
    (Filter.mem_of_superset hu ((cubeInterior_subset_cb x.val).trans cb_sub_cube))
  exact hc.congr (eventually_of_mem hu fun y hy =>
    (Set.indicator_of_mem (cubeInterior_subset_cb x.val hy) _).symm)

lemma loc_bound (a : Low) (z : E3) : |loc φ x a z| ≤ directionNorm σ hσ X φ := by
  by_cases hz : z ∈ cb x.val
  · rw [loc,Set.indicator_of_mem hz]; exact trace_le_direction φ x a (cb_sub_cube hz)
  · rw [loc,Set.indicator_of_notMem hz,abs_zero]; exact apply_nonneg _ _

def coord (a : Low) : BlockL2 x.val :=
  (φ.val.ofLp x).ofLp ⟨a.val,mem_mi.mpr ((mem_mi.mp a.property).trans hσ)⟩

theorem pair_loc (a : Low) (ψ : Sm) :
    (∫ r, (ψ:E3 → ℝ) r * loc φ x a r) = ⟪coord φ x a,smoothL2 x.val ψ⟫_ℝ := by
  rw [L2.inner_def]
  have he : (fun r => (ψ:E3 → ℝ) r * loc φ x a r) =
      (cb x.val).indicator (fun r => (ψ:E3 → ℝ) r * fieldTrace φ x a r) := by
    funext r; by_cases h : r ∈ cb x.val <;> simp [loc,h]
  rw [he,integral_indicator (cb_meas _)]
  refine integral_congr_ae ?_
  filter_upwards [smoothL2_ae x.val ψ,((fieldHasTraces φ).1 x a).2] with r h₁ h₂
  simp [coord,h₁,h₂,mul_comm]

def IsPartial (f g : E3 → ℝ) (i : Fin 3) (U : Set E3) : Prop :=
  ∀ ψ : Sm, tsupport (ψ : E3 → ℝ) ⊆ U →
    (∫ r, (pd i ψ : E3 → ℝ) r * f r) = -(∫ r, (ψ : E3 → ℝ) r * g r)

lemma weak (a : Low) (ψ : Sm) (hψ : tsupport (ψ : E3 → ℝ) ⊆ cubeInterior x.val) :
    ⟪coord φ x a,smoothL2 x.val ψ⟫_ℝ =
      (-1:ℝ)^order a.val * ⟪coord φ x (zeroIndex 2),smoothL2 x.val (testDeriv a.val ψ)⟫_ℝ :=
  φ.property.1 x ⟨_,mem_mi.mpr ((mem_mi.mp a.property).trans hσ)⟩ ψ hψ

lemma test_first (i : Fin 3) (ψ : Sm) :
    testDeriv (first i).val ψ = pd i ψ ∧ order (first i).val = 1 := by
  fin_cases i <;> simp [first,testDeriv,order]

lemma test_second (i j : Fin 3) (ψ : Sm) :
    testDeriv (second i j).val ψ = pd i (pd j ψ) ∧ order (second i j).val = 2 := by
  fin_cases i <;> fin_cases j <;> simp [second,testDeriv,order,pow_two,Module.End.mul_apply,pd_comm]
  all_goals exact pd_comm _ _ _

theorem weak_first (i : Fin 3) :
    IsPartial (loc φ x (zeroIndex 2)) (loc φ x (first i)) i (cubeInterior x.val) := by
  intro ψ hψ
  rw [pair_loc,pair_loc,weak φ x (first i) _ hψ,(test_first i ψ).1,(test_first i ψ).2]
  ring

theorem weak_second (i j : Fin 3) :
    IsPartial (loc φ x (first i)) (loc φ x (second i j)) j (cubeInterior x.val) := by
  intro ψ hψ
  have hp : tsupport (pd j ψ : E3 → ℝ) ⊆ cubeInterior x.val := by
    refine Set.Subset.trans (closure_minimal ?_ isClosed_closure) hψ
    intro r hr
    by_contra hn
    exact hr (by rw [pd_apply,fderiv_of_notMem_tsupport ℝ hn,zero_apply])
  rw [pair_loc,pair_loc,weak φ x _ _ hp,weak φ x (second i j) _ hψ,(test_first i _).1,
    (test_first i ψ).2,(test_second i j ψ).1,(test_second i j ψ).2]
  ring

end
end ConformalPhi4.BMS.Spatial
