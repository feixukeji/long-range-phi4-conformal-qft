import ConformalPhi4.WardInitialStep

/-! Follow the exact corner recurrence from a shifted mark. The
number of steps to enter the source space depends only on the box. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}
open BMS.Reality FSp
variable (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hu : UnitsSmall P ε)
  (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
variable {U : PairPlan P} (hU : U.Ready D ε) {T : ℝ}
  (hj : Located B j) (ht : mass j ≤ T)

lemma shell_bounds (A : D.Dynamics P ε) :
    0 < Abstract.shell P.L (scalingDimension ε) ∧ Abstract.shell P.L (scalingDimension ε) < 1 := by
  have := dim_lower A
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _,
    Real.rpow_lt_one_of_one_lt_of_neg P.L1 (by linarith)⟩

include ht in
lemma mass_le (A : D.Dynamics P ε) (i : ℕ) : mass (sourceAt P.L (scalingDimension ε) j i) ≤ T := by
  have h := shell_bounds A
  have hn : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  rw [sourceAt_mass P.odd.pos]
  exact (mul_le_of_le_one_left hn (pow_le_one₀ h.1.le h.2.le)).trans ht

include hc in
lemma propagate_real {w : Data A} (hw : RealData w) (n : ℕ) (j : E3 → ℝ) (i : ℕ) :
    RealData (propagate A g m n j w i) := by
  induction i with
  | zero => exact hw
  | succ i ih => rw [propagate]; exact (oneMark_real hc ih _ _).relabel

include hc hU hj ht in
theorem finite_steps (n : ℕ) (hk : Volume.Input A (2*P.κ) B k) (i : ℕ) :
    let F := propagate A g m n j (values k) i
    let a := if i = 0 then 2*P.κ else P.κ
    (∃ u : Family A, values u = F ∧ Volume.Input A a (regionAt P.L B i) u) ∧
    large A 0 0 a F ≤ ENNReal.ofReal (stepPrice U T)^i * large A 0 0 (2*P.κ) (values k) := by
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := hU.mode.2.trans (pow_le_one₀ hε.le hε')
  induction i with
  | zero =>
    exact ⟨⟨k,rfl,hk⟩,by simp [propagate]⟩
  | succ i ih =>
    obtain ⟨⟨u,hu,hi⟩,hb⟩ := ih
    have hκ : (if i = 0 then 2*P.κ else P.κ) = P.κ ∨
        (if i = 0 then 2*P.κ else P.κ) = 2*P.κ := by split <;> simp
    have ha := hi.double hκ
    obtain ⟨hf,hg⟩ := first_step hc hU (located_iterate hj P.odd (scalingDimension ε) i)
      (mass_le ht A i) (n+i) ha
    rw [← hu] at hb
    have h := hg.trans (mul_le_mul_of_nonneg_left ((large_double hκ).trans hb) zero_le)
    dsimp only
    rw [propagate,← hu,if_neg (Nat.succ_ne_zero i),regionAt_succ,pow_succ',mul_assoc]
    refine ⟨realize h₀ (isPoly_blockAtLayer P.odd.pos (cover_poly P.odd ha.1)) hf ?_,h⟩
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha.2.2.1) hg

lemma centered (P : Plan N) {r i : ℕ} (hi : r ≤ i) : regionAt P.L (blocks r) i = {Δ₀} := by
  have h := (region_small P.odd (by have := P.L180; omega) r i).1
  have he : blocks 0 = {Δ₀} := by
    have h₀ : Tiling.box (0:Grid) 0 = {0} := by ext x; simp [Tiling.mem_box,funext_iff]
    rw [blocks,h₀,image_singleton]; rfl
  rw [Nat.sub_eq_zero_of_le hi,he] at h
  have hn (j : ℕ) : (regionAt P.L (blocks r) j).Nonempty := by
    induction j with
    | zero => exact (blocks_poly P.odd.pos r).1.1
    | succ j ih => rw [regionAt_succ]; exact (ih.image _).image _
  exact (subset_singleton_iff.mp h).resolve_left (hn i).ne_empty

def run (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (f : Test) :=
  propagate A g m n (f ∘ euclid) (seed A g m n r f)

def prefixPrice (D : DCutoff) (U : PairPlan P) (M T : ℝ) (r : ℕ) :=
  max 1 (stepPrice U T) ^ (r+1) * startPrice D P M r

lemma step_price_le (D : DCutoff) (U : PairPlan P) (M T : ℝ) {i r : ℕ} (hi : i ≤ r+1) :
    stepPrice U T ^ i * startPrice D P M r ≤ prefixPrice D U M T r :=
  mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (step_pos U T).le (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi)) (start_pos _ _ _ _).le

include hc hu hf hr hU in
theorem finite_start (n : ℕ) (ht : mass (f ∘ euclid) ≤ T) :
    ∃ w : A.RealV, w.val.val = run A g m n r f (r+1) ∧
      Anchored.size w.val ≤ prefixPrice D U M T r := by
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := hU.mode.2.trans (pow_le_one₀ A.S.small.range.1.le hε')
  obtain ⟨hv,hf',_,k,hk,hk'⟩ := shifted_unit hc hU.source.small hu h₀ hf hr n
  have hj := (encloses_blocks hr hf.1).located hf.compact
  obtain ⟨⟨v,he,ha⟩,hb⟩ := finite_steps hc hU hj ht n hk' (r+1)
  rw [centered P (Nat.le_succ r),if_neg (Nat.succ_ne_zero r)] at ha
  rw [if_neg (Nat.succ_ne_zero r),← he,hk] at hb
  rw [hk] at he
  let w := ha.vector (mem_singleton_self Δ₀)
  have hw : w.val = run A g m n r f (r+1) := he
  have hreal : RealData w.val := by rw [hw]; exact propagate_real hc hv n _ _
  refine ⟨⟨w,hreal⟩,hw,?_⟩
  have hp := step_pos U T
  have hs := start_pos D P M r
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ prefixPrice D U M T r by unfold prefixPrice; positivity)).mp
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (step_price_le D U M T (r := r) le_rfl))
  rw [Anchored.size_eq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hp.le]
  exact hb.trans (mul_le_mul_of_nonneg_left hf' zero_le)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
