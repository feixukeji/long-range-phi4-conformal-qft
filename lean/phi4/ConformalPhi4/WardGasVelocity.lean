import ConformalPhi4.WardGasDifferential

/-! Evaluate the differential on a smooth field. The finite gas
coefficients agree with the actual activities of the canonical orbit. -/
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
open Ins Polymer Cluster Extraction
variable (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent) (y : Blk)
    {Λ : Finset Blk}

def evaluated (A : D.Dynamics P ε) (φ : Sm) (u : Data A) (X : Finset Blk) :=
  u X (restrictSmooth A.S.rg.σ A.S.rg.hσ X φ)

def variedCell (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent)
    (z : ℂ) (y : Blk) :=
  let u := A.input g m n
  cellFactor (u.g+z*dotG A x) (u.m+z*dotM A x) (Frame.variance₀ A)
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ)

def variedActivity (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent)
    (z : ℂ) (Y : Finset Blk) :=
  let u := A.input g m n
  let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ
  qFactor P.L (u.g+z*dotG A x) (u.m+z*dotM A x) (A.J.D.C:E3 → ℝ) u.w ψ +
    (u.R Y ψ + z*(dotR A x).val Y ψ)

lemma varied_zero :
    variedActivity A g m n φ x 0 = evaluated A φ (A.bulkInput g m n) := by
  funext Y
  simp only [variedActivity,zero_mul,add_zero]; rfl

def cellVelocity (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent) (y : Blk) :=
  dotCell A g m n x y (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ)

lemma varied_cell_deriv :
    HasDerivAt (fun z => variedCell A g m n φ x z y) (cellVelocity A g m n φ x y) 0 := by
  have h := A.trace_bound (X := {y}) (i := y.lev) (by simp)
  exact (cell_change h (A.input g m n).g (A.input g m n).m (dotG A x) (dotM A x)
    (Frame.variance₀ A)).value (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ)

lemma Critical.varied_activity_deriv {A : D.Dynamics P ε} {g m : ℝ} (H : A.Critical g m) (n : ℕ) (φ : Sm) (x : A.Tangent) (hY : Level X) :
    HasDerivAt (fun z => variedActivity A g m n φ x z X)
      (evaluated A φ (dotK A g m n x) X) 0 := by
  let u := A.input g m n
  let χ := restrictSmooth A.S.rg.σ A.S.rg.hσ X φ
  have ht := A.trace_bound hY
  have hq := ht.localQ_regular (L := P.L) 0 1 (H.finite n) (A.bounded_C X)
  have h₁ := (q_change ht u.g u.m (dotG A x) (dotM A x) _ _ hq).value χ
  have h₂ : HasDerivAt (fun z => u.R X χ + z*(dotR A x).val X χ) ((dotR A x).val X χ) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℂ)).mul_const ((dotR A x).val X χ)).const_add (u.R X χ))
  exact h₁.add h₂

lemma touching_eval (h : X ⊆ Λ) :
    evaluated A φ (touchingFactor A g m n y) X =
      BulkGas.around (Tch P.L) Λ (evaluated A φ (A.bulkInput g m n)) y X := by
  unfold evaluated touchingFactor BulkGas.around
  have he : (fat (Tch P.L) X {y}).filter (fun S => {y} ∪ U S = X) =
      (fat (Tch P.L) Λ {y}).filter (fun S => {y} ∪ U S = X) := by
    ext S
    simp only [fat,mem_filter,mem_fams]
    refine ⟨fun ⟨⟨⟨a,b⟩,c⟩,e⟩ => ⟨⟨⟨fun Z hZ => (a Z hZ).trans h,b⟩,c⟩,e⟩,
      fun ⟨⟨⟨_,b⟩,c⟩,e⟩ => ⟨⟨⟨?_,b⟩,c⟩,e⟩⟩
    intro Z hZ i hi
    rw [← e]
    exact mem_union_right _ (mem_U.mpr ⟨Z,hZ,hi⟩)
  rw [← he]
  refine sum_congr rfl fun S hS => ?_
  split_ifs
  · rfl
  refine prod_congr rfl fun Z hZ => ?_
  have hs := (mem_fams.mp (mem_filter.mp (mem_filter.mp hS).1).1).1 Z hZ
  rw [BMS.Unit.eval,dif_pos hs,restrictField_restrictSmooth]

lemma block_eval (h : X ⊆ Λ) :
    evaluated A φ (blockData A g m n y x) X =
      BulkGas.mark (Tch P.L) Λ (cellVelocity A g m n φ x)
        (variedActivity A g m n φ x 0) (evaluated A φ (dotK A g m n x)) y X := by
  rw [BulkGas.mark,varied_zero,← touching_eval A g m n φ y h]
  unfold evaluated blockData cellInsertion share BulkGas.allot cellVelocity
  simp only [Pi.add_apply]
  by_cases hy : y ∈ X
  · rw [dif_pos hy,if_pos hy,restrictField_restrictSmooth]
  rw [dif_neg hy,if_neg hy]
  have hz : touchingFactor A g m n y X = fun _ => 0 := by
    funext u
    refine sum_eq_zero fun S hS => False.elim (hy ?_)
    rw [← (mem_filter.mp hS).2]
    exact mem_union_left _ (mem_singleton_self _)
  rw [hz,mul_zero]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
