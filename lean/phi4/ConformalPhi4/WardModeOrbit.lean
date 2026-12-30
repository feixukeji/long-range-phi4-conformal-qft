import ConformalPhi4.WardModeCoordinates
import ConformalPhi4.WardWickFamily

/-! Real-linear functionals on the anchored space. The pre-projection
is defined on complex activities, with no imposed symmetry. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open BMS.Projection FSp
variable (j : Mode) {v r s : A.V Δ₀}

def averageData (A : D.Dynamics P ε) (v : A.V y) : RemainderData A.S.rg.σ A.S.rg.hσ :=
  fun X => meanMark A.J.M.P (A.representative v X)

def fineV (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) : RemainderData A.S.rg.σ A.S.rg.hσ :=
  fun _ => tilde P.L ε A.J.D.cov (A.input g m k).g (A.input g m k).m

def coordinate (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : Mode) (v : A.V Δ₀) :=
  j.total P.L (ctAt P.L ε A.J.D.cov) (A.averageData v) (A.fineV g m k)

lemma average_regular (v : A.V y) (X) (hx : IsPoly P.L 0 X) : Regular (A.averageData v X) :=
  (A.local_est.mean_jet P.κp.le A.alpha_nonneg A.radius_pos hx.2 _ (rep_field v X)).1

lemma integrable_average (v : A.V y) (X) (hx : IsPoly P.L 0 X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    Integrable (fun ζ => A.representative v X
      (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ + φ)) A.J.M.P := by
  have hs : zeroFieldNorm A.S.rg.t (A.representative v X) ≠ ⊤ := by
    rw [congrFun (rep_eq v) X]
    exact ne_top_of_le_ne_top (Anchored.spec v).star (le_polymerNorm P.odd.pos le_rfl hx _)
  exact (A.local_est.taylorFluctuation 0 X hx _ (ENNReal.add_ne_top.mpr
    ⟨hs,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rep_field v X)⟩)).1 φ

lemma average_comb {a b : ℝ} (he : v = a • r + b • s) (X) (hx : IsPoly P.L 0 X) :
    Comb (a:ℂ) (b:ℂ) (A.averageData v X) (A.averageData r X) (A.averageData s X) := by
  intro φ
  have h₀ (ψ) : A.representative v X ψ =
      (a:ℂ)*A.representative r X ψ + (b:ℂ)*A.representative s X ψ := by
    rw [congrFun (rep_eq v) X,congrFun (rep_eq r) X,congrFun (rep_eq s) X,he]
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
      Complex.real_smul]
  simp only [averageData,meanMark,h₀]
  rw [integral_add ((integrable_average r X hx φ).const_mul (a:ℂ))
    ((integrable_average s X hx φ).const_mul (b:ℂ)),integral_const_mul,integral_const_mul]

theorem coordinate_comb {a b : ℝ} (he : v = a • r + b • s) :
    A.coordinate g m k j v = (a:ℂ)*A.coordinate g m k j r + (b:ℂ)*A.coordinate g m k j s := by
  exact j.total_comb _ P.odd.pos (average_comb he) (average_regular r) (average_regular s)
    (fun _ hx => (A.trace_bound hx.2).potential_regular MeasurableSet.univ _ _ _)
    (fun _ hx => A.trace_bound hx.2)

def coordinateMap (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : Mode) : A.V Δ₀ →ₗ[ℝ] ℂ where
  toFun := A.coordinate g m k j
  map_add' u v := by
    simpa using coordinate_comb (g := g) (m := m) (k := k) j
      (show u + v = (1:ℝ) • u + (1:ℝ) • v by simp)
  map_smul' a v := by
    simpa [Complex.real_smul] using coordinate_comb (g := g) (m := m) (k := k) j
      (show a • v = a • v + (0:ℝ) • v by simp)

def realCoordinate (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : Mode) : A.V Δ₀ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (A.coordinateMap g m k j)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
