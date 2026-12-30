import ConformalQFT.WightmanMotion
import Mathlib.LinearAlgebra.Matrix.Block

/-! Ordinary translations in the projective null cone, including the
preferred lift. The last component is fixed by preservation of the form. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped Matrix
namespace ConformalQFT.Spacetime
noncomputable section
set_option maxHeartbeats 1600000

def translationMatrix (a : R3) : GroupMatrix :=
  !![1,0,0,a 0,0;
     0,1,0,a 1,0;
     0,0,1,a 2,0;
     0,0,0,1,0;
     a 0,-a 1,-a 2,-interval a / 2,1]

lemma translation_vec (a : R3) (v : Ambient) : translationMatrix a *ᵥ v =
    ![v 0+a 0*v 3,v 1+a 1*v 3,v 2+a 2*v 3,v 3,
      v 4+a 0*v 0-a 1*v 1-a 2*v 2-interval a/2*v 3] := by
  funext i
  fin_cases i <;> simp [translationMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

lemma translation_det (a : R3) : (translationMatrix a).det = 1 := by
  let A := translationMatrix a
  let j : Fin 5 := 3
  let B := A.submatrix j.succAbove j.succAbove
  have hB : B.IsLowerTriangular := by
    intro i k hik
    fin_cases i <;> fin_cases k <;>
      first | exfalso; exact (by decide : ¬ _ ) hik | rfl
  have hd : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hB]
    exact Finset.prod_eq_one fun i _ => by fin_cases i <;> rfl
  change A.det = 1
  rw [Matrix.det_succ_row A j,Finset.sum_eq_single j]
  · rw [hd]
    rw [show A j j = 1 from rfl]
    norm_num [j]
  · intro k _ hk
    have h : A j k = 0 := by
      fin_cases k <;> first | rfl | exact (hk rfl).elim
    rw [h,mul_zero,zero_mul]
  · simp

def translation (a : R3) : Motion := ⟨translationMatrix a,translation_det a, fun v => by
  rw [translation_vec]
  simp [metric,interval]
  ring⟩

@[simp] lemma translation_zero : translation 0 = 1 := by
  refine Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
  change translationMatrix 0 *ᵥ v = (1 : GroupMatrix) *ᵥ v
  rw [translation_vec,Matrix.one_mulVec]
  funext i
  fin_cases i <;> simp [interval]

lemma translation_add (a b : R3) : translation (a+b) = translation a * translation b := by
  refine Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
  change translationMatrix (a+b) *ᵥ v = (translationMatrix a * translationMatrix b) *ᵥ v
  rw [← Matrix.mulVec_mulVec,translation_vec,translation_vec,translation_vec]
  funext i
  fin_cases i <;> simp [interval] <;> ring

@[fun_prop] lemma continuous_translation : Continuous translation := by
  suffices h : Continuous translationMatrix from h.subtype_mk _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [translationMatrix,interval] <;> fun_prop

@[simp] lemma translation_denom (a x : R3) : denominator (translation a).val x = 1 := by
  change (translationMatrix a *ᵥ sectionPoint x) 3 = _
  rw [translation_vec]
  rfl

@[simp] lemma translation_chart (a x : R3) : chart (translation a).val x = x+a := by
  ext i
  simp only [chart,WithLp.ofLp_toLp,translation_denom,div_one]
  change (translationMatrix a *ᵥ sectionPoint x) (i.castAdd 2) = _
  rw [translation_vec]
  fin_cases i <;> simp [sectionPoint,Fin.castAdd]

def translationPath (a : R3) : Lift :=
  pathOf (fun t => translation ((t : ℝ) • a)) (by fun_prop) (by simp)

lemma translationPath_spec (a : R3) : isTranslation (translationPath a) a := by
  refine ⟨fun t => translation_denom ((t:ℝ) • a),fun x => ?_⟩
  change chart (translation ((↑(1:Time):ℝ) • a)).val x = _
  simp

theorem translations_exist (a : R3) : ∃ p : Lift, isTranslation p a :=
  ⟨translationPath a,translationPath_spec a⟩

end
end ConformalQFT.Spacetime
