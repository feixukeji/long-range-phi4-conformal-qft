import ConformalPhi4.WardHoleGas

/-! Single- and double-hole estimates in the finite terminal boxes.
Only convergence of individual ratios is used to pass to the limit. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε)

include H in
lemma box_cast (k r : ℕ) (X) : boxRatio A g m k X r 0 =
    (endRatio (Tch P.L) (blocks r) (fun _ => site A g m k) (poly A g m k) X : ℂ) := by
  have he (Y) : gOut (Tch P.L) (blocks r)
      (fun x => Complex.exp (-potentialAt A g m k {x} 0))
      (fun Z => A.bulkInput g m k Z 0) Y =
      (outsideGas (Tch P.L) (blocks r) (fun _ => site A g m k) (poly A g m k) Y : ℂ) := by
    simp only [gOut,outsideGas,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,
      Complex.ofReal_exp,Complex.ofReal_neg,poly_cast H,← site_cast]
  simp only [boxRatio,map_zero,endRatio,Complex.ofReal_div,he]

include H hε in
theorem box_bounds (k : ℕ) (hx : X ⊆ blocks r) :
    let a := boxRatio A g m k X r 0
    ‖a‖ ≤ 2^X.card ∧ ‖a-1‖ ≤ 2^X.card * (2/Real.log 2) *
      (vacuumBudget P * ε + 6*unitStar P ε) := by
  intro a
  obtain ⟨hp,hb,hc⟩ := (end_gas H hε k (blocks_level r)).single hx
    ((abs_nonneg _).trans (site_cost H hε k))
  unfold a
  rw [box_cast H,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨hb,hc⟩

include H hε in
theorem box_pair (k : ℕ) (hx : X ⊆ blocks r) (hy : Y ⊆ blocks r) (hxy : Disjoint X Y)
    {d : ℕ} (hg : d = 0 ∨ BlockGap X Y (d+1:ℝ)) :
    let a := fun U => boxRatio A g m k U r 0
    ‖a (X ∪ Y) - a X * a Y‖ ≤
      2^(X.card + Y.card) * (2/Real.log 2) * (6*unitStar P ε / 2^d) := by
  intro a
  have hd : Volume.Gap (Tch P.L) (blocks r) X Y d := by
    rcases hg with rfl|h
    · exact fun _ _ => Nat.zero_le _
    exact bridge_length P.odd.pos (blocks_level r) hx hy h
  simp only [a,box_cast H,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (end_gas H hε k (blocks_level r)).connected hx hy hxy hd

def Limits (A : D.Dynamics P ε) (g m : ℝ) :=
  ∀ k X, Level X → Tendsto (fun r => boxRatio A g m k X r 0) atTop (𝓝 (hole A g m k X))

variable (hl : Limits A g m)

include hl H in
lemma hole_real (k : ℕ) (hX : Level X) : conj (hole A g m k X) = hole A g m k X := by
  have h := hl k X hX
  refine tendsto_nhds_unique ((continuous_star.continuousAt.tendsto.comp h).congr
    (fun r => ?_)) h
  change conj (boxRatio A g m k X r 0) = _
  rw [box_cast H,Complex.conj_ofReal]

include hl H hε in
theorem hole_bounds (k : ℕ) (hX : Level X) :
    let a := hole A g m k X
    ‖a‖ ≤ 2^X.card ∧ ‖a-1‖ ≤ 2^X.card * (2/Real.log 2) *
      (vacuumBudget P * ε + 6*unitStar P ε) := by
  have ht := hl k X hX
  exact ⟨le_of_tendsto ht.norm ((exhaustion hX).mono fun _ hx => (box_bounds H hε k hx).1),
    le_of_tendsto (ht.sub_const 1).norm ((exhaustion hX).mono fun _ hx => (box_bounds H hε k hx).2)⟩

include hl H hε in
theorem hole_pair (k : ℕ) (hx : Level X) (hy : Level Y) (hxy : Disjoint X Y)
    {d : ℕ} (hg : d = 0 ∨ BlockGap X Y (d+1:ℝ)) :
    let a := hole A g m k
    ‖a (X ∪ Y) - a X * a Y‖ ≤
      2^(X.card + Y.card) * (2/Real.log 2) * (6*unitStar P ε / 2^d) := by
  have hu : Level (X ∪ Y) := fun x h => (mem_union.mp h).elim (hx x) (hy x)
  refine le_of_tendsto ((hl k _ hu).sub ((hl k X hx).mul (hl k Y hy))).norm ?_
  filter_upwards [exhaustion hx,exhaustion hy] with r h₁ h₂
  exact box_pair H hε k h₁ h₂ hxy hg

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
