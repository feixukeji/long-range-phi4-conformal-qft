import ConformalQFT.Spacetime
import ConformalPhi4.MeasureLevel
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Analytic.Constructions

/-! Ordered Euclidean values of the holomorphic vacuum distributions
determine analytic functions at every separated configuration. -/
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {x : Fin n → R3}

lemma separate_times (hx : x ∈ Conf (Fin n) R3) :
    ∃ (A : R3 ≃ₗᵢ[ℝ] R3) (p : Equiv.Perm (Fin n)), ordered (A ∘ x ∘ p) := by
  have ha : ∀ᵐ v : R3, ∀ i j, i ≠ j → ⟪x i - x j,v⟫_ℝ ≠ 0 := by
    simp only [ae_all_iff]
    intro i j hij
    let w := x i - x j
    have hw : w ≠ 0 := sub_ne_zero.mpr (fun he => hij (hx he))
    let f := (innerSL ℝ w).toLinearMap
    have hh : volume (LinearMap.ker f : Set R3) = 0 := by
      apply Measure.addHaar_submodule
      intro ht
      have h : w ∈ LinearMap.ker f := ht.symm ▸ Submodule.mem_top
      have hz : ⟪w,w⟫_ℝ = 0 := LinearMap.mem_ker.mp h
      exact hw (inner_self_eq_zero.mp hz)
    rw [ae_iff]
    apply measure_mono_null _ hh
    intro z hz
    change ¬ ⟪x i-x j,z⟫_ℝ ≠ 0 at hz
    exact LinearMap.mem_ker.mpr (not_not.mp hz)
  obtain ⟨v,hv,hne⟩ := (ha.and (volume.ae_ne (0:R3))).exists
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl,norm_smul_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  let A := ConformalPhi4.refl (u - timePlane.normal)
  have hA : A u = timePlane.normal := Submodule.reflection_sub (hu.trans timePlane.unit.symm)
  let t (i) := A (x i) 0
  have he (i) : t i = ‖v‖⁻¹ * ⟪x i,v⟫_ℝ := by
    have h := A.inner_map_map u (x i)
    rw [hA,show u = ‖v‖⁻¹ • v from rfl,real_inner_smul_left,real_inner_comm (x i) v] at h
    simpa [t,timePlane,EuclideanSpace.inner_single_left] using h
  have hi : Function.Injective t := by
    intro i j h
    rw [he,he] at h
    by_contra hne'
    apply hv i j hne'
    rw [inner_sub_left,sub_eq_zero]
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hne)) h
  exact ⟨A,Tuple.sort t,(Tuple.monotone_sort t).strictMono_of_injective
    (hi.comp (Tuple.sort t).injective)⟩

lemma wick_mem (hx : ordered x) : wick ∘ x ∈ tube n := by
  intro i j hij
  have h : 0 < x j 0 - x i 0 := sub_pos.mpr (hx hij)
  simp [timelike,interval,imag,wick,h,show 0 < (x j 0 - x i 0)^2 from sq_pos_of_pos h]

def place (A : R3 ≃ₗᵢ[ℝ] R3) (p : Equiv.Perm (Fin n)) (x : Fin n → R3) :=
  A ∘ x ∘ p

lemma order_near (A : R3 ≃ₗᵢ[ℝ] R3) (p : Equiv.Perm (Fin n)) (hx : ordered (place A p x)) :
    ∀ᶠ y in 𝓝 x, ordered (place A p y) := by
  unfold ordered StrictMono
  simp only [eventually_all]
  intro i j hij
  have hc (k : Fin n) : Continuous (fun y => place A p y k 0) := by
    unfold place; fun_prop
  exact (isOpen_lt (hc i) (hc j)).mem_nhds (hx hij)

lemma eval_wick_analytic (A : R3 ≃ₗᵢ[ℝ] R3) (p : Equiv.Perm (Fin n)) :
    AnalyticAt ℝ (fun y => wick ∘ place A p y) x := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  have hh (j : Fin 3) : AnalyticAt ℝ (fun y => (↑(A (y (p i)) j) : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp
      (((EuclideanSpace.proj j).comp (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R3) (p i)))).analyticAt x)
  fin_cases j
  · exact (hh 0).mul analyticAt_const
  · exact hh 1
  · exact hh 2

theorem analytic_of_reconstruction {S : Moments} {Δ : ℝ} (h₁ : E1 S) (h₃ : E3 S)
    (h : Reconstruction Δ S) : OffDiagonalAnalytic S := by
  obtain ⟨H,hH,hH',hH'',V,U,_,hw,_⟩ := h
  intro n x hx
  obtain ⟨A,p,ht⟩ := separate_times hx
  obtain ⟨W,ha,he,_⟩ := hw n
  have hA : AnalyticAt ℝ W (wick ∘ place A p x) := (ha _ (wick_mem ht)).restrictScalars
  have hW : AnalyticAt ℝ (fun y => (W (wick ∘ place A p y)).re) x :=
    (Complex.reCLM.analyticAt _).comp
      (hA.comp (f := fun y => wick ∘ place A p y) (eval_wick_analytic A p))
  refine hW.congr ?_
  filter_upwards [order_near A p ht,isOpen_conf.mem_nhds hx] with y hy hconf
  have h' := h₁ n A 0 (y ∘ p) (Function.Injective.comp hconf p.injective)
  simp only [add_zero] at h'
  exact (congrArg Complex.re (he _ hy)).trans (h'.trans (h₃ n p _ hconf))

end
end ConformalQFT.Spacetime
