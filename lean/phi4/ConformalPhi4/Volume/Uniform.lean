import ConformalPhi4.Volume.JetBudget

/-! Closure of the rooted bound for the actual torus background. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Cluster Classical

attribute [local irreducible] Dg fibreLoss
local instance (priority := high) ubEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]

def bulkCost (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :=
  jetCost A.S.rg.h P.κ (torusK A g m n a)

omit [NeZero P.L] in
lemma RootBound.replace {k l : Pol a ℝ} {b m n : ℝ} (h : RootBound b k m)
    (hb : 0 ≤ b) (hn : ∀ X, 0 ≤ l X) (hl : ∀ X, l X ≤ k X) (he : m ≤ n) :
    RootBound b l n := by
  refine ⟨hn,fun x => le_trans ?_ ((h.bound x).trans he)⟩
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hl X) (pow_nonneg hb _)

theorem torusK_uniform (room : Room A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) :
    let K := torusK A g m n a
    let k := bulkCost a A g m n
    (∀ X, JetBd A.S.rg.h P.κ X (K X) (k X) ∧ hCost A.S.rg.h P.κ X (K X) ≠ ⊤) ∧
      RootBound (latticeBase (D.center P.L ε)) k (1/54) := by
  induction n generalizing a with
  | zero =>
    dsimp only [bulkCost,jetCost]
    rw [torusK_zero]
    simp only [Pi.zero_apply,cost_zero,ENNReal.toReal_zero]
    exact ⟨fun _ => ⟨JetBd.zero _ _ _,by simp⟩,fun _ => ENNReal.toReal_nonneg,
      fun i => by norm_num [rootSum,jetCost,cost_zero]⟩
  | succ n ih =>
    have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
    obtain ⟨hk,hb⟩ := ih ha'
    let k := bulkCost (a*P.L) A g m n
    let c := fibreLoss P.L
    let d := D.center P.L ε
    let cost := stepCost a P.L c (pCost A) (diskRate (diskRadius A)) k
    have hp := pCost_pos A
    have hr : 0 ≤ diskRate (diskRadius A) := by
      have := zero_lt_one.trans room.disk
      unfold diskRate; positivity
    have hd := A.S.pos
    have ht : 0 ≤ shortBudget P d := by
      have := P.Ap
      have := P.Cp
      unfold shortBudget latticeBase d; positivity
    have hL : 180 ≤ P.L := by exact_mod_cast (show (180:ℝ) ≤ P.L by linarith [P.large])
    have hv : RootBound (latticeBase d) cost (nextBudget P d) :=
      step_sum (by omega) P.odd hL (fibreLoss_one _) hp.le hr (reserve_one _) room.gap
        (jetCost_supported (torusK_supported A g m n) _ _) hb (by norm_num) ht
        (small_jets ha' room.small hc n) (show 27 * nextBudget P d ≤ 1 by
          have he : nextBudget P d ≤ 1/54 := room.sum
          linarith)
    have hu (X) : JetBd A.S.rg.h P.κ X (torusK A g m (n+1) a X) (cost X) := by
      rw [torusK]
      exact step_jet ha hc room.small n (lawAt_spec A a) room.strong
        (torusK_local A g m n) (fun Y => (hk Y).1) hb.nonneg room.disk X
    refine ⟨fun X => ⟨(hu X).sharpen,ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu X).cost⟩,
      hv.replace (by unfold latticeBase; positivity) (fun _ => ENNReal.toReal_nonneg)
        (fun X => ?_) room.sum⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu X).cost).trans_eq
      (ENNReal.toReal_ofReal (hv.nonneg X))

theorem uniform_jet_family (h : Boosted P 27) (D : DCutoff) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m →
      ∀ n a : ℕ, ∀ [NeZero a], 29 ≤ a →
        RootBound (latticeBase (D.center P.L ε)) (bulkCost a A g m n) (1/54) := by
  filter_upwards [room_eventually h D] with ε hr A g m hc n a _ ha
  exact (torusK_uniform (hr A) hc n ha).2

omit [NeZero P.L] in
lemma weight_paid {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (h : B ≤ latticeBase d)
    {n : ℕ} (hn : 28 ≤ n) : B^n ≤ B^28 * d^2 * latticeBase d ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb : d^2 * (latticeBase d)^28 = 1 := by
    unfold latticeBase
    rw [← Real.rpow_mul_natCast hd.le,show -(1/14:ℝ) * (28:ℕ) = -2 by norm_num,
      Real.rpow_neg hd.le,Real.rpow_two,mul_inv_cancel₀ (by positivity)]
  rw [pow_add,pow_add,mul_assoc,← mul_assoc (d^2),hb,one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB h k) (pow_nonneg hB _)

end
end ConformalPhi4.Volume
