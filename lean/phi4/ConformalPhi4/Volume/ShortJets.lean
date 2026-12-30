import ConformalPhi4.Volume.TorusJet

/-! The short-set part of both rooted bounds, with the actual periodic
activities and no loss at the root. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {n : ℕ}
  {X : Finset (Site a)} {f : Site a → Grid} {h κ : ℝ}

omit [NeZero a] [NeZero P.L] in
lemma lifted_direction (hx : Lift X f) (hh : 0 ≤ h) {ψ : Sm} (hf : Direction h X ψ) :
    directionNorm 6 (by decide) (X.image (block 0 ∘ f))
      (restrictSmooth 6 (by decide) _ ψ) ≤ h := by
  refine directionNorm_restrict_le ψ hh ?_
  intro x hxm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxm
  exact hf.2 (f i) (by rwa [hx.sectionOn _ hi])

omit [NeZero P.L] in
theorem Lift.jet_cost (hx : Lift X f) (hh : 0 < h) (κ : ℝ)
    {u : Sm → ℂ} {v : Data A} (hr : ∀ Y, Regular (v Y))
    (he : ∀ φ ∈ periodicSet a, u φ = evalData A v (X.image (block 0 ∘ f)) φ) :
    hCost h κ X u ≤ fieldNorm h κ (v (X.image (block 0 ∘ f))) ∧
    zeroCost h X u ≤ zeroFieldNorm h (v (X.image (block 0 ∘ f))) := by
  let Y := X.image (block 0 ∘ f)
  obtain ⟨K,hK⟩ := hr Y
  have ha (φ) (hp : φ ∈ periodicSet a) (ψ) (hf : Direction h X ψ) :
      ENNReal.ofReal (Jn 9 (along u φ ψ) 0) ≤
        fieldJet h (v Y) (restrictSmooth 6 (by decide) Y φ) := by
    have hj : along u φ ψ = fun t => K (restrictSmooth 6 A.S.rg.hσ Y φ +
        t • restrictSmooth 6 A.S.rg.hσ Y ψ) := by
      funext t
      rw [along,he _ (hf.line hp t),hK,evalData,map_add,map_smul]
      rfl
    rw [hj,← hK]
    exact diagonalJet_le_activityJet _ hh K.smooth _ _ (lifted_direction hx hh.le hf) le_rfl
  constructor
  · refine iSup_le fun φ => iSup_le fun hp => iSup_le fun ψ => iSup_le fun hf => ?_
    rw [ENNReal.ofReal_div_of_pos (reg_pos ..),reg_lift hp hx]
    exact (ENNReal.div_le_div_right (ha φ hp ψ hf) _).trans
      (le_iSup (fun θ => fieldJet h (v Y) θ / ENNReal.ofReal (largeReg κ θ)) _)
  refine iSup_le fun ψ => iSup_le fun hf => ?_
  have hu := ha 0 (periodic_zero _) ψ hf
  rw [map_zero] at hu
  exact hu

omit [NeZero P.L] in
lemma h_pos (A : D.Dynamics P ε) : 0 < A.S.rg.h := by
  change 0 < activityRadius P.c (D.center P.L ε)
  have := A.S.pos
  have := P.cp
  unfold activityRadius
  positivity

omit [NeZero P.L] in
lemma t_pos (A : D.Dynamics P ε) : 0 < A.S.rg.t :=
  Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _

theorem short_jets (ha : 29 ≤ a) (e : P.A * ε ≤ 1) (hc : A.Critical g m) (k : ℕ) (b : Grid) :
    let t := D.center P.L ε
    let w := fun X : Finset (Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
    let K := torusK A g m k a
    (∑ X ∈ shortAt a b, w X * hCost A.S.rg.h P.κ X (K X)) ≤
      ENNReal.ofReal (P.CL * t^(1/2:ℝ)) + ENNReal.ofReal (P.A * t^(3/4-ηB)) ∧
    (∑ X ∈ shortAt a b, w X * zeroCost A.S.rg.t X (K X)) ≤
      ENNReal.ofReal (P.CL * t^2) + ENNReal.ofReal (P.A * t^(11/4-ηB)) := by
  intro t w K
  have hu := short_bulk (a := a) e hc k b
  have hx (X) (hX : X ∈ shortAt a b) : Lift X (rooted b X) :=
    (rooted_spec (mem_filter.mp hX).2.2.1 (mem_filter.mp hX).2.2.2).1
  exact ⟨(sum_le_sum (fun X hX => mul_le_mul_of_nonneg_left
    ((hx X hX).jet_cost (h_pos A) P.κ (u := K X) (regular_bulk hc k)
      (fun _ hp => torusK_eq hc k ha (hx X hX) hp)).1 zero_le)).trans hu.1,
    (sum_le_sum (fun X hX => mul_le_mul_of_nonneg_left
    ((hx X hX).jet_cost (t_pos A) P.κ (u := K X) (regular_bulk hc k)
      (fun _ hp => torusK_eq hc k ha (hx X hX) hp)).2 zero_le)).trans hu.2⟩

end
end ConformalPhi4.Volume
