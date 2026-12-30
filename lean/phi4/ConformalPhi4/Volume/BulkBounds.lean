import ConformalPhi4.Volume.Uniform

/-! The two original weights. The short polymers use the autonomous
bounds and the other polymers pay two powers of the reference coupling. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Cluster Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]

lemma mem_short_iff (i : Site a) (X : Finset (Site a)) :
    X ∈ shortAt a (rep i) ↔ Conn Adj X ∧ i ∈ X ∧ X.card < a := by
  simp [shortAt]

local instance (priority := high) bbEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

lemma combine_roots (ha : 29 ≤ a) {d B b : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (h : B ≤ latticeBase d) {k u : Pol a ℝ}
    (hk : RootBound (latticeBase d) k (1/54)) (hn : ∀ X, 0 ≤ u X)
    (hs : Supported u) (hu : ∀ X, u X ≤ k X)
    (ht : ∀ i : Site a, ∑ X ∈ shortAt a (rep i), B^X.card * u X ≤ b) :
    RootBound B u (b + B^28*d^2) := by
  refine ⟨hn,fun i => ?_⟩
  let S := (univ : Finset (Site a)).powerset.filter (fun X => i ∈ X)
  have he : S.filter (fun X => Conn Adj X ∧ X.card < a) = shortAt a (rep i) := by
    ext X
    rw [mem_short_iff]
    simp only [S,mem_filter,mem_powerset,subset_univ,true_and]
    tauto
  unfold rootSum
  rw [← sum_filter_add_sum_filter_not S (fun X => Conn Adj X ∧ X.card < a),he]
  refine add_le_add (ht i) ?_
  have hh : 0 ≤ latticeBase d := hB.trans h
  have hx := (hk.bound i).trans (by norm_num : (1:ℝ)/54 ≤ 1)
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ B^28*d^2) hx)
  unfold rootSum
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro X hm
    by_cases hc : Conn Adj X
    · have ht := (mem_filter.mp hm).2
      have hl : 28 ≤ X.card := by by_contra! h'; exact ht ⟨hc,by omega⟩
      rw [← mul_assoc]
      exact mul_le_mul (weight_paid hd hB h hl) (hu X) (hn _) (by positivity)
    rw [hs X hc,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hh _) (hk.nonneg _))
  exact fun _ _ _ => mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hh _) (hk.nonneg _))

omit [NeZero a] in
lemma weighted_real {L : ℕ} {s : Finset (Finset (Site a))} {u : Pol a ℝ≥0∞}
    {c : ℝ} (hc : 0 ≤ c)
    (hu : (∑ X ∈ s, ENNReal.ofReal ((L:ℝ)^(5*X.card)) * u X) ≤ ENNReal.ofReal c) :
    (∑ X ∈ s, ((L:ℝ)^5)^X.card * (u X).toReal) ≤ c := by
  apply (ENNReal.ofReal_le_ofReal_iff hc).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine le_trans (sum_le_sum fun X _ => ?_) hu
  rw [← pow_mul,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le zero_le

def starCost (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :=
  fun X => (zeroCost A.S.rg.t X (torusK A g m n a X)).toReal

def coeff (P : Plan N) := P.CL + P.A + ((P.L:ℝ)^5)^28

theorem bulk_roots (room : Room A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) :
    RootBound ((P.L:ℝ)^5) (bulkCost a A g m n) (coeff P * (D.center P.L ε)^(1/2:ℝ)) ∧
    RootBound ((P.L:ℝ)^5) (starCost a A g m n) (coeff P * (D.center P.L ε)^2) := by
  obtain ⟨hk,hb⟩ := torusK_uniform room hc n ha
  let d := D.center P.L ε
  let B := (P.L:ℝ)^5
  have hB : 0 ≤ B := by unfold B; positivity
  have hd := A.S.pos
  have hl : d ≤ 1 := A.S.range.2.trans room.small
  have h₁ : B ≤ latticeBase d := (le_mul_of_one_le_left hB one_le_two).trans room.weight
  have hg := P.Ap
  have hh := P.Cp
  have hq : d^2 ≤ d^(1/2:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num)
  have hr : d^(3/4-ηB) ≤ d^(1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num [ηB])
  have hz : d^(11/4-ηB) ≤ d^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num [ηB])
  have he := jetCost_supported (torusK_supported (a := a) A g m n) A.S.rg.h P.κ
  have hs : Supported (starCost a A g m n) := by
    intro X hx
    simp only [starCost,torusK_supported A g m n X hx,zero_cost_zero,ENNReal.toReal_zero]
  have hle (X) : starCost a A g m n X ≤ bulkCost a A g m n X :=
    ENNReal.toReal_mono (hk X).2 (zeroCost_le room.radii _ _ _)
  constructor
  · have hu := combine_roots ha hd hB h₁ hb hb.nonneg he (fun _ => le_rfl)
      (b := P.CL*d^(1/2:ℝ)+P.A*d^(3/4-ηB)) (fun i => by
        refine weighted_real (L := P.L) (u := fun X => hCost A.S.rg.h P.κ X (torusK A g m n a X))
          (by unfold d; positivity) ?_
        rw [ENNReal.ofReal_add (by unfold d; positivity) (by unfold d; positivity)]
        exact (short_jets ha room.small hc n (rep i)).1)
    refine hu.replace hB hu.nonneg (fun _ => le_rfl) ?_
    unfold coeff
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hg.le))
      (mul_le_mul_of_nonneg_left hq (pow_nonneg hB _))
  have hu := combine_roots ha hd hB h₁ hb (fun _ => ENNReal.toReal_nonneg) hs hle
    (b := P.CL*d^2+P.A*d^(11/4-ηB)) (fun i => by
      refine weighted_real (L := P.L) (u := fun X => zeroCost A.S.rg.t X (torusK A g m n a X))
        (by unfold d; positivity) ?_
      rw [ENNReal.ofReal_add (by unfold d; positivity) (by unfold d; positivity)]
      exact (short_jets ha room.small hc n (rep i)).2)
  refine hu.replace hB hu.nonneg (fun _ => le_rfl) ?_
  unfold coeff
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hg.le)) le_rfl

def bulkConstant (P : Plan N) := coeff P * (1 + P.A)^2

theorem torusK_bounds (room : Room A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) :
    RootBound ((P.L:ℝ)^5) (bulkCost a A g m n) (bulkConstant P * ε^(1/2:ℝ)) ∧
    RootBound ((P.L:ℝ)^5) (starCost a A g m n) (bulkConstant P * ε^2) := by
  obtain ⟨hu,hv⟩ := bulk_roots room hc n ha
  have hk : 0 ≤ coeff P := by have := P.Ap; have := P.Cp; unfold coeff; positivity
  have he := A.S.small.range.1
  have hh := P.Ap
  have h := A.S.range.2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one : P.A ≤ 1 + P.A) he.le)
  constructor
  · refine hu.replace (by positivity) hu.nonneg (fun _ => le_rfl) ?_
    rw [bulkConstant,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow A.S.pos.le h (by norm_num :
      (0:ℝ) ≤ 1/2)).trans ?_) hk
    rw [Real.mul_rpow (by positivity) he.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine hv.replace (by positivity) hv.nonneg (fun _ => le_rfl) ?_
  rw [bulkConstant,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.S.pos.le h _) hk

end
end ConformalPhi4.Volume
