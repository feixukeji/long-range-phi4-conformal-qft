import ConformalQFT.MeshMatched
import ConformalQFT.MeshLinearAvg
import ConformalPhi4.BMS.Regularity

/-! Field parity of the mesh step. Changing the signs of both the
background field and the fluctuation preserves every local factor. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open private point_shrink from ConformalQFT.MeshShrink

variable {L σ : ℕ} {hσ : 2 ≤ σ}

section
variable {M : ℕ} {X Z : Finset Blk} {u : Input σ hσ}

private lemma potential_even (hM : Odd M) (g m : ℂ) (b : ℝ) (φ : BMS.Field σ hσ X) :
    meshPotential M ∅ g m b (-φ) = meshPotential M ∅ g m b φ := by
  rw [wick_poly, poly_even hM]

private lemma weighted_even (hM : Odd M) (L i : ℕ) (g m : ℂ) (C : Site → ℝ) (w : Kernels)
    (φ : BMS.Field σ hσ X) :
    Q.weighted M L i g m C w (-φ) = Q.weighted M L i g m C w φ := by
  have h₁ (x y a b : ℝ) : W11 (-x) (-y) a b = W11 x y a b := by unfold W11; ring
  have h₂ (x y a b : ℝ) : W22 (-x) (-y) a b = W22 x y a b := by unfold W22; ring
  have h₃ (x y a b : ℝ) : W33 (-x) (-y) a b = W33 x y a b := by unfold W33; ring
  simp only [Q.weighted, potential_even hM, meshQ, pairValue, wickPair, readSite,
    fieldValue_neg, h₁, h₂, h₃]

private lemma activity_even (hM : Odd M) (hs : SupportedOnPolymers L 0 u.R)
    (hu : RemainderSymmetry L 0 u.R) (C : Site → ℝ) (φ : BMS.Field σ hσ X) :
    u.activity M L 0 C X (-φ) = u.activity M L 0 C X φ := by
  rw [Input.activity, Input.activity, weighted_even hM]
  by_cases hx : IsPoly L 0 X
  · rw [hu.even X hx]
  · rw [hs X hx, hs X hx]

/-- For the mixed terms the value and the partial derivative change
sign together at the same site of the parent block. -/
private lemma extract_even (hM : Odd M) (ho : Odd L) (d c : ℝ) (v : ℕ → Site → ℝ)
    (g : ℂ) (a : Coefficients) (W : Finset Blk) {l : Blk} (φ : BMS.Field σ hσ {l}) :
    meshExtract M L d c v g a W (-φ) = meshExtract M L d c v g a W φ := by
  have hv (y : E3) (hy : y ∈ cb l) : blockValue (-φ) y = -blockValue φ y :=
    trace_neg φ ⟨l,Finset.mem_singleton_self _⟩ _ (cb_sub_cube hy)
  have hp (y : E3) (hy : y ∈ cb l) (j : Fin 3) :
      blockPartial (-φ) j y = -blockPartial φ j y :=
    trace_neg φ ⟨l,Finset.mem_singleton_self _⟩ _ (cb_sub_cube hy)
  have h₄ : Even (4:ℕ) := ⟨2,rfl⟩
  have hq : meshExtractQ (M*L) v g c W (-φ) = meshExtractQ (M*L) v g c W φ := by
    unfold meshExtractQ
    congr 2
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hv _ (point_in_cb (hM.mul ho) l hz)]
    simp only [onsite, wick4, wick2, neg_sq, h₄.neg_pow]
  have hr : meshExtractR M L d W a (-φ) = meshExtractR M L d W a φ := by
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x hx =>
      congrArg (· / (M:ℂ)^3) (Finset.sum_congr rfl fun z hz => ?_)
    have hy : (point (M*L) z).ofLp ∈ cb l := by
      rw [point_shrink, ← (Finset.mem_filter.mp hx).2]
      exact shrink_cb ho x ⟨_, point_in_cb hM x hz, rfl⟩
    simp only [extractionValue, extractionPolynomial, hv _ hy, hp _ hy, mul_neg,
      Complex.ofReal_neg, neg_sq, h₄.neg_pow, neg_mul, neg_neg]
  rw [meshExtract, meshExtract, hq, hr]

private lemma omitted_even (hM : Odd M) (ho : Odd L) (d : ℝ) (g m : ℂ) (b : ℝ)
    (φ : BMS.Field σ hσ Z) :
    Mesh.Step.omitted M ho d g m b (-φ) = Mesh.Step.omitted M ho d g m b φ := by
  funext x
  simp only [Mesh.Step.omitted, Mesh.Step.pull, map_neg, potential_even hM]

private lemma counter_even (hM : Odd M) (ho : Odd L) (d c : ℝ) (v : ℕ → Site → ℝ)
    (g : ℂ) (a : Coefficients) (φ : BMS.Field σ hσ Z) :
    Mesh.Step.counter M L d c v g a (-φ) 1 = Mesh.Step.counter M L d c v g a φ 1 := by
  rw [Mesh.Step.counter_one, Mesh.Step.counter_one]
  funext W l
  simp only [map_neg, extract_even hM ho]

private lemma fluct_even (hM : Odd M) (ho : Odd L) (P : Measure Sm)
    (hp : P.map (fun ζ => -ζ) = P) (hs : SupportedOnPolymers L 0 u.R)
    (hu : RemainderSymmetry L 0 u.R) (d : ℝ) (C : Site → ℝ) (b : ℝ)
    (φ : BMS.Field σ hσ Z) (Λ : Finset Blk) (w : Blk → ℂ) :
    fluctStep L P Λ w (Mesh.Step.factorK M ho d C b u (-φ) 1)
        (Mesh.Step.factorP M ho d u.g u.m (C 0) b (-φ) 1) =
      fluctStep L P Λ w (Mesh.Step.factorK M ho d C b u φ 1)
        (Mesh.Step.factorP M ho d u.g u.m (C 0) b φ 1) := by
  have flip (f : Sm → ℂ) : (∫ ζ, f ζ ∂P) = ∫ ζ, f (-ζ) ∂P := by
    have he := integral_map_equiv (μ := P) (MeasurableEquiv.neg Sm) f
    change (∫ ζ, f ζ ∂P.map (fun ζ => -ζ)) = _ at he
    rwa [hp] at he
  have hK (Y : Finset Blk) (ζ : Sm) :
      Mesh.Step.factorK M ho d C b u (-φ) 1 Y (-ζ) = Mesh.Step.factorK M ho d C b u φ 1 Y ζ := by
    simp only [Mesh.Step.factorK, double_one, map_neg, ← neg_add, activity_even hM hs hu]
  have hP (x : Blk) (ζ : Sm) :
      Mesh.Step.factorP M ho d u.g u.m (C 0) b (-φ) 1 x (-ζ) =
        Mesh.Step.factorP M ho d u.g u.m (C 0) b φ 1 x ζ := by
    simp only [Mesh.Step.factorP, Mesh.Step.pull, single_one, localDifference,
      map_neg, ← neg_add, potential_even hM]
  funext Y
  unfold fluctStep Reblock.𝒮 Extraction.act
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold Reblock.wgt
  split_ifs
  · dsimp only
    rw [flip]
    simp only [Pi.mul_apply, Finset.prod_apply, hK, hP]
  · rfl

end

theorem even_step (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (hp : P.map (fun ζ => -ζ) = P) (u : Input σ hσ) (hs : SupportedOnPolymers L 0 u.R)
    (hu : RemainderSymmetry L 0 u.R) (Z : Finset Blk) (φ : BMS.Field σ hσ Z) :
    (meshStep F s ho k P u).R Z (-φ) = (meshStep F s ho k P u).R Z φ := by
  have hM : Odd (L^k) := ho.pow
  simp only [meshStep, weighted_even (hM.mul ho), Mesh.Step.path, finiteStep,
    omitted_even hM ho, counter_even hM ho, fluct_even hM ho P hp hs hu]

end ConformalQFT.Lattice.Mesh
