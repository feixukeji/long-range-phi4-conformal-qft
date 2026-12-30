import ConformalQFT.SpinUniquenessReplica

/-! Signs of the half-sum and half-difference. The coefficient of every
off-diagonal pair is strictly positive in both copies. A bounded linear
factor can therefore be removed while preserving the sign tests. -/

namespace ConformalQFT.Lattice.Uniqueness.Replica
open MeasureTheory Set Filter Topology Griffiths Spec
open private Griffiths.good_single_pair from ConformalQFT.GriffithsReplica
noncomputable section
set_option maxHeartbeats 1700000
variable {s g m : ℝ} {D E : Finset Site}

def U (i : D) (t : PairSpace D) := halfSum D t i
def V (i : D) (t : PairSpace D) := halfDiff D t i

lemma U_eq (i : D) (t : PairSpace D) : U i t = (t.1 i + t.2 i)/2 := by
  simp [U,halfSum,div_eq_inv_mul,mul_add]

lemma V_eq (i : D) (t : PairSpace D) : V i t = (t.1 i - t.2 i)/2 := by
  simp [V,halfDiff,div_eq_inv_mul]

lemma U_cont (i : D) : Continuous (U i) := by simp_rw [show U i = _ from funext (U_eq i)]; fun_prop
lemma V_cont (i : D) : Continuous (V i) := by simp_rw [show V i = _ from funext (V_eq i)]; fun_prop

def channel (p : Bool) (i : D) := if p then U i else V i
def edge (p : Bool) (i j : D) (t : PairSpace D) := channel p i t * channel p j t
def base (t : PairSpace E) : PairSigns E := (anchor (halfSum E t),anchor (halfDiff E t))

def GoodTest (F : PairSpace D → ℝ) :=
  ∀ (E : Finset Site) (h : D ⊆ E) (t : PairSpace E),
    Good (base t) (fun e => F (pairRead h (mix e t)))

def Invariant (H : PairSpace D → ℝ) :=
  ∀ (E : Finset Site) (h : D ⊆ E) (t : PairSpace E) (e : PairSigns E),
    H (pairRead h (mix e t)) = H (pairRead h t)

lemma U_read (h : D ⊆ E) (i : D) (t : PairSpace E) :
    U i (pairRead h t) = U (D := E) ⟨i.val,h i.property⟩ t := rfl
lemma V_read (h : D ⊆ E) (i : D) (t : PairSpace E) :
    V i (pairRead h t) = V (D := E) ⟨i.val,h i.property⟩ t := rfl

lemma U_mix (i : E) (t : PairSpace E) (e : PairSigns E) :
    U i (mix e t) = flip e.1 (halfSum E t) i := by
  rw [U_eq]
  change ((flip e.1 (halfSum E t) i + flip e.2 (halfDiff E t) i) +
    (flip e.1 (halfSum E t) i - flip e.2 (halfDiff E t) i)) / 2 = _
  ring

lemma V_mix (i : E) (t : PairSpace E) (e : PairSigns E) :
    V i (mix e t) = flip e.2 (halfDiff E t) i := by
  rw [V_eq]
  change ((flip e.1 (halfSum E t) i + flip e.2 (halfDiff E t) i) -
    (flip e.1 (halfSum E t) i - flip e.2 (halfDiff E t) i)) / 2 = _
  ring

lemma flipU_good (t : PairSpace E) (i : E) :
    Good (base t) (fun e => Griffiths.flip e.1 (halfSum E t) i) :=
  good_flip_comp (G := PairSigns E) (halfSum E t) i (base t)
    (MonoidHom.fst (Signs E) (Signs E)) rfl

lemma flipV_good (t : PairSpace E) (i : E) :
    Good (base t) (fun e => Griffiths.flip e.2 (halfDiff E t) i) :=
  good_flip_comp (G := PairSigns E) (halfDiff E t) i (base t)
    (MonoidHom.snd (Signs E) (Signs E)) rfl

lemma U_good (i : D) : GoodTest (U i) := by
  intro E h t
  exact (flipU_good t ⟨i.val,h i.property⟩).congr fun e =>
    (U_mix ⟨i.val,h i.property⟩ t e).symm

lemma V_good (i : D) : GoodTest (V i) := by
  intro E h t
  exact (flipV_good t ⟨i.val,h i.property⟩).congr fun e =>
    (V_mix ⟨i.val,h i.property⟩ t e).symm

lemma U_square (i : D) : Invariant (fun t => U i t ^ 2) := by
  intro E h t e
  exact (congrArg (· ^ 2) (U_mix ⟨i.val,h i.property⟩ t e)).trans
    (flip_sq e.1 (halfSum E t) ⟨i.val,h i.property⟩)

lemma V_square (i : D) : Invariant (fun t => V i t ^ 2) := by
  intro E h t e
  exact (congrArg (· ^ 2) (V_mix ⟨i.val,h i.property⟩ t e)).trans
    (flip_sq e.2 (halfDiff E t) ⟨i.val,h i.property⟩)

lemma channel_good (p : Bool) (i : D) : GoodTest (channel p i) := by
  cases p
  · exact V_good _
  · exact U_good _

lemma channel_sq (p : Bool) (i : D) : Invariant (fun t => channel p i t ^ 2) := by
  cases p
  · exact V_square _
  · exact U_square _

lemma channel_cont (p : Bool) (i : D) : Continuous (channel p i) := by
  cases p
  · exact V_cont _
  · exact U_cont _

lemma edge_cont (p : Bool) (i j : D) : Continuous (edge p i j) :=
  (channel_cont _ _).mul (channel_cont _ _)

lemma edge_good (p : Bool) (i j : D) : GoodTest (edge p i j) :=
  fun _ h t => (channel_good p i _ h t).mul (channel_good p j _ h t)

lemma edge_sq (p : Bool) (i j : D) : Invariant (fun t => edge p i j t ^ 2) := by
  intro E h t e
  simp only [edge,mul_pow,channel_sq p i E h t e,channel_sq p j E h t e]

lemma source_good {b c : Space E} (hc : ∀ i, |c i| ≤ b i) (t : PairSpace E) :
    Good (base t) (fun e => Real.exp (∑ i : E,
      ((mix e t).1 i * b i + (mix e t).2 i * c i))) := by
  refine Good.exp (Good.sum Finset.univ (fun (i : E) e =>
    (mix e t).1 i * b i + (mix e t).2 i * c i) fun i => ?_)
  have hu := flipU_good t i
  have hv := flipV_good t i
  have ha : 0 ≤ b i + c i := by linarith [(abs_le.mp (hc i)).1]
  have hd : 0 ≤ b i - c i := sub_nonneg.mpr (abs_le.mp (hc i)).2
  refine ((hu.mul (Good.const ha)).add (hv.mul (Good.const hd))).congr fun e => ?_
  change _ = (flip e.1 (halfSum E t) i + flip e.2 (halfDiff E t) i) * b i +
    (flip e.1 (halfSum E t) i - flip e.2 (halfDiff E t) i) * c i
  ring

lemma W2_eq (s g m : ℝ) (b c : Space E) (t : PairSpace E) :
    W2 s g m b c t =
      Real.exp (logW s g m 0 t.1 + logW s g m 0 t.2) *
        Real.exp (∑ i, (t.1 i * b i + t.2 i * c i)) := by
  simp only [W2,exponent,← Real.exp_add,Finset.sum_add_distrib]
  rw [add_add_add_comm]

lemma W2_good (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ)
    {b c : Space E} (hc : ∀ i, |c i| ≤ b i) (t : PairSpace E) :
    Good (base t) (fun e => W2 s g m b c (mix e t)) := by
  simp_rw [W2_eq]
  refine Good.mul ?_ (source_good hc t)
  simp only [Real.exp_add]
  exact good_weight_pair (a := base t) hs g (m := m) le_rfl (le_refl 0)
    (fun e => Griffiths.flip e.1 (halfSum E t)) (fun e => Griffiths.flip e.2 (halfDiff E t))
    (flipU_good t) (flipV_good t)
    (fun i e => (flip_sq e.1 _ i).trans (flip_sq (base t).1 _ i).symm)
    (fun i e => (flip_sq e.2 _ i).trans (flip_sq (base t).2 _ i).symm)

lemma weight_deleted (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ) {b c : Space E}
    (hc : ∀ i, |c i| ≤ b i) (t : PairSpace E) (p : Bool) (i j : E) :
    Good (base t) (fun e => W2 s g m b c (mix e t) *
      Real.exp (-(2*J s i j) * edge p i j (mix e t))) := by
  let u (e : PairSigns E) := Griffiths.flip e.1 (halfSum E t)
  let v (e : PairSigns E) := Griffiths.flip e.2 (halfDiff E t)
  have hu (k : E) : Good (base t) (fun e => u e k) :=
    flipU_good t k
  have hv (k : E) : Good (base t) (fun e => v e k) :=
    flipV_good t k
  let P (k l : E) (e : PairSigns E) := 2 * J s k l * (u e k*u e l + v e k*v e l) -
    (if k = i then if l = j then 2 * J s i j * edge p i j (mix e t) else 0 else 0)
  let S (k : E) (e : PairSigns E) :=
    single s g m 0 (u e k + v e k) + single s g m 0 (u e k - v e k)
  have hP (k l : E) : Good (base t) (P k l) := by
    have hk := Good.const (a := base t) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (J_nonneg hs k l))
    by_cases h : k = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := h
      cases p
      · refine (hk.mul ((hu k).mul (hu l))).congr fun e => ?_
        simp [P,edge,channel,V_mix,u,v]; ring
      · refine (hk.mul ((hv k).mul (hv l))).congr fun e => ?_
        simp [P,edge,channel,U_mix,u,v]; ring
    refine (hk.mul (((hu k).mul (hu l)).add ((hv k).mul (hv l)))).congr fun e => ?_
    by_cases h' : k = i
    · simp [P,h',show l ≠ j from fun he => h ⟨h',he⟩]
    simp [P,h']
  have hw : Good (base t) (fun e => Real.exp (∑ k, ((∑ l, P k l e) + S k e))) := by
    refine Good.exp_sum Finset.univ (fun k e => (∑ l, P k l e) + S k e) fun k => ?_
    simp only [Real.exp_add]
    refine (Good.sum Finset.univ (P k) (hP k)).exp.mul ?_
    exact Griffiths.good_single_pair s g (m := m) le_rfl (le_refl 0) (fun e => u e k)
      (fun e => v e k) (hu k) (hv k)
      (fun e => (flip_sq e.1 (halfSum E t) k).trans (flip_sq (base t).1 _ k).symm)
      (fun e => (flip_sq e.2 (halfDiff E t) k).trans (flip_sq (base t).2 _ k).symm)
  refine ((source_good hc t).mul hw).congr fun e => ?_
  have hh (k l : E) : 2 * J s k l * (u e k*u e l + v e k*v e l) =
      J s k l * (mix e t).1 k * (mix e t).1 l + J s k l * (mix e t).2 k * (mix e t).2 l := by
    change _ = J s k l * (u e k + v e k) * (u e l + v e l) +
      J s k l * (u e k - v e k) * (u e l - v e l)
    ring
  have hdel : (∑ k : E, ∑ l : E,
      if k = i then if l = j then 2 * J s i j * edge p i j (mix e t) else 0 else 0) =
      2 * J s i j * edge p i j (mix e t) := by
    rw [Finset.sum_comm]; simp
  have hS (k : E) : S k e = single s g m 0 ((mix e t).1 k) + single s g m 0 ((mix e t).2 k) := rfl
  simp only [W2_eq,← Real.exp_add,P,hh,hS,Finset.sum_add_distrib,Finset.sum_sub_distrib,hdel,logW]
  congr 1
  ring

end
end ConformalQFT.Lattice.Uniqueness.Replica
