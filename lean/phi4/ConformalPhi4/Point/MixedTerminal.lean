import ConformalPhi4.Point.MixedRoute

/-! 真实末端读数的两深度比较。沿途只替换等价的单位，末端用零场喷射。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling FSp Volume EndPoint Initial
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B T J : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Frame A g μ C B} {j : E3 → ℝ} {n : ℕ}
variable (G : F.Context U) (hT : 0 ≤ T) (hj : Located {Δ₀} j) (ht : mass j ≤ T)
  (Q : ∀ i, Change F (n+i) (Initial.sourceAt P.L (scalingDimension ε) j i)
    (sourceBound U.src T))

def centeredValue (F : Frame A g μ C B) (n : ℕ) (j : E3 → ℝ) (v : A.RealV) (l : ℕ) :=
  result A g μ n l j (F.unitR n) + result A g μ n l j v

include G hT hj ht in
theorem mixed_terminal (v : A.RealV) (l : ℕ) :
    let p := F.mixedRoute n (fun i => (Q i).map) v
    |F.centeredValue n j v l - (p l).1| ≤ A.combined (p l).2.val := by
  intro p
  let a := Initial.sourceAt P.L (scalingDimension ε) j
  have loc (i : ℕ) : Located {Δ₀} (a i) := by
    induction i with
    | zero => exact hj
    | succ i hi => unfold a; rw [Initial.sourceAt_succ]; exact located_center P hi _
  have mass_le (i) : mass (a i) ≤ T :=
    (source_cap A hT ht i).trans (mul_le_of_le_one_right hT
      (pow_le_one₀ (rate_budget U T).pos.le (rate_budget U T).sl.le))
  let R := fun (i : ℕ) (w : A.RealV) => result A g μ (n+i) (l-i) (a i) w
  have inv (i : ℕ) (hi : i ≤ l) :
      F.centeredValue n j v l = (p i).1 * R i (F.unitR (n+i)) + R i (p i).2 := by
    induction i with
    | zero =>
      change _ = (1:ℝ) * result A g μ n (l-0) j (F.unitR n) + result A g μ n (l-0) j v
      rw [one_mul]; rfl
    | succ i ih =>
      rw [ih (by omega)]
      have hz : l-i = l-(i+1)+1 := by omega
      have h := UnitLaws.den F G.links.input G.ready G.small hT (Q i) G.links.units
        (loc i) (mass_le i) (l-(i+1)) (c := (p i).1) (w := (p i).2)
        (d := F.scalarR (n+i) (p i).2) (w' := (p (i+1)).2) rfl
      unfold R
      rw [hz,← Nat.add_assoc n i 1,show a (i+1) = BoxStep.nextSource P.L (scalingDimension ε) (a i) from Initial.sourceAt_succ ..]
      exact h
  have hl : R l (F.unitR (n+l)) = 1 := by
    unfold R; rw [Nat.sub_self]; exact F.end_unit G.links.input G.cuts _ _
  rw [inv l le_rfl,hl,mul_one,add_sub_cancel_left]
  unfold R
  rw [Nat.sub_self]
  exact (terminal_star (G.links.input.bound (n+l)) (p l).2).trans (le_max_left _ _)

def endPrice (U : PairPlan P) (T J : ℝ) :=
  let k := scalarCap U T
  let s := sourceRate P
  let r := decayRate P
  (Abstract.Budget.fast k s r + Abstract.Budget.inc k s r / (1-r)) * (1+J)

lemma endPrice_nn (U : PairPlan P) (T : ℝ) (hJ : 0 ≤ J) : 0 ≤ endPrice U T J := by
  have hb := rate_budget U T
  exact mul_nonneg (add_nonneg hb.fn (div_nonneg hb.ic (sub_nonneg.mpr hb.lt.le)))
    (add_nonneg zero_le_one hJ)

include G hT hj ht in
theorem centered_tail {v : A.RealV} (hJ : 0 ≤ J) (hv : A.combined v.val ≤ J * ε) (n : ℕ)
    (i l : ℕ) (hil : i ≤ l) :
    |F.centeredValue n j v l - F.centeredValue n j v i| ≤
      ε * (2 * endPrice U T J) * decayRate P ^ i := by
  have hc (i : ℕ) : mass (Initial.sourceAt P.L (scalingDimension ε) j i) ≤ T :=
    (source_cap A hT ht i).trans (mul_le_of_le_one_right hT
      (pow_le_one₀ (rate_budget U T).pos.le (rate_budget U T).sl.le))
  have loc (i : ℕ) : Located {Δ₀} (Initial.sourceAt P.L (scalingDimension ε) j i) := by
    induction i with
    | succ i hi => rw [Initial.sourceAt_succ]; exact located_center P hi _
    | zero => exact hj
  let Q := fun i => Classical.choice
    (F.change G.ready.source G.small (loc i).1 (hc i) (n+i))
  let p := F.mixedRoute n (fun i => (Q i).map) v
  have hb := rate_budget U T
  have hε := A.S.small.range.1
  have h₀ : |(p 0).1| + A.combined (p 0).2.val / ε ≤ 1+J := by
    change |(1:ℝ)| + A.combined v.val / ε ≤ _
    rw [abs_one]
    exact add_le_add le_rfl ((div_le_iff₀ hε).mpr hv)
  have he (i) : |F.centeredValue n j v i - (p i).1| ≤ ε * (A.combined (p i).2.val / ε) := by
    rw [mul_div_cancel₀ _ hε.ne']
    exact mixed_terminal G hT hj ht Q v i
  obtain ⟨a,_,ha⟩ := hb.epsilon_tail (z := F.centeredValue n j v) (mixed_recursion G hT ht Q v)
    hε.le (A.S.small.range.2.trans (by norm_num)) h₀ he
  have ht' (k) : |F.centeredValue n j v k - a| ≤ ε * endPrice U T J * decayRate P ^ k := by
    unfold endPrice
    dsimp only
    rw [← mul_assoc ε]
    exact ha k
  refine (abs_sub_le _ a _).trans ?_
  rw [abs_sub_comm a]
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.rp.le hb.lt.le hil)
    (mul_nonneg hε.le (endPrice_nn U T hJ))
  exact (add_le_add ((ht' l).trans hq) (ht' i)).trans_eq (by ring)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
