import ConformalQFT.RadialGapHits

/-! Telescope the changes of the single-point representatives on one
layer, keeping the finite-volume identity before the exterior shift. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Point (Leaf)
open Point.Labels Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ}
    {ι : Type} [DecidableEq ι] {s : Finset ι} {a b t : ℝ} [NeZero P.L]
    {p : ι → Leaf A g m n a} {q : ι → Leaf A g m (n+1) b}
local notation "J" => crude U C r
local notation "T" => Point.contactCap P ε r

lemma telescope (d : Limit.PointCase F U ν) (s : Finset ι) (f : Finset ι → Cylinder)
    (hc : ∀ i ∈ s, ∀ u ⊆ s, i ∉ u → Carried F n l k (f (insert i u) - f u) a) :
    Carried F n l k (f s - f ∅) (s.card*a) := by
  have h (u : Finset ι) (hu : u ⊆ s) : Carried F n l k (f u - f ∅) (u.card*a) := by
    induction u using Finset.induction_on with
    | empty => simpa using Carried.zero d n l k
    | @insert i u hi ih =>
      have hv := (insert_subset_iff.mp hu).2
      have h := (hc i (hu (mem_insert_self ..)) u hv hi).add (ih hv)
      rw [sub_add_sub_cancel] at h
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact h
  exact h s subset_rfl

def raw (p : ι → Leaf A g m n a) (i : ι) := (p i).raw.seq
def clean (p : ι → Leaf A g m n a) (i : ι) := (p i).clean.seq

lemma replace_leaves (d : Limit.PointCase F U ν) (k : ℕ) (hs : s.card = r)
    (hp : ∀ i ∈ s, AtCenter P l (p i).raw.site) (ha : 0 < a)
    (ht : 0 < t) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → sepFactor (p i).raw.site (p j).raw.site ≤ t) :
    Carried F n l k (many A g m n s (raw p) - many A g m n s (clean p))
      (r * ((2:ℝ)^r * (J^l * (t * T * a^r)))) := by
  let z := fun u : Finset ι => fun j => if j ∈ u then (p j).raw else (p j).clean
  let f := fun u => many A g m n s (fun j => (z u j).seq)
  have h₁ : f s = many A g m n s (raw p) :=
    many_eq _ _ _ _ (fun _ hj => by simp [z,hj,raw])
  have h₀ : f ∅ = many A g m n s (clean p) :=
    many_eq _ _ _ _ (fun _ _ => by simp [z,clean])
  rw [← h₁,← h₀,← hs]
  refine telescope d s f fun i hi u _ hu => ?_
  have hz (j : ι) : (z u j).site = (p j).raw.site := by
    unfold z
    split
    · rfl
    exact (p j).place
  have h := correction d k (notMem_erase i s)
    (show (insert i (s.erase i)).card ≤ s.card by rw [insert_erase hi])
    (hp i hi) (p := z u) (fun j hj => by rw [hz]; exact hp j (mem_erase.mp hj).2)
    (fun j _ => by unfold z; split; exact (p j).rawReal; exact (p j).cleanReal)
    ha (fun j _ => by unfold z; split; exact (p j).rawCost; exact (p j).cleanCost)
    ht (fun j hj => by rw [hz]; exact hd i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    (p i).raw.before.admitted (p i).clean.before.admitted (p i).adjustment
  unfold pinAt at h
  rw [insert_erase hi] at h
  have h₂ (j) (_ : j ∈ s) : (z (insert i u) j).seq =
      Function.update (fun j => (z u j).seq) i (p i).raw.seq j := by
    by_cases hj : j = i
    · simp [hj,z]
    simp [z,hj]
  have h₃ (j) (_ : j ∈ s) : (z u j).seq =
      Function.update (fun j => (z u j).seq) i (p i).clean.seq j := by
    by_cases hj : j = i
    · simp [hj,z,hu]
    simp [hj]
  unfold f
  rwa [many_eq A g m n h₂,many_eq A g m n h₃]

def layerCost (U : PairPlan P) (C ε : ℝ) (r : ℕ) :=
  r * (2:ℝ)^r * Point.contactCap P ε r + count r * fee U C r ^ r

omit [NeZero P.L] in
lemma layer_nn (A : D.Dynamics P ε) (U : PairPlan P) (C : ℝ) (r : ℕ) :
    0 ≤ layerCost U C ε r := by
  have := Point.contactCap_pos A r
  have := zero_lt_one.trans_le (fee_bounds U C r).1
  unfold layerCost count
  positivity

lemma next_leaves (d : Limit.PointCase F U ν) (hs : s.card = r) (hn : s.Nonempty)
    (hp : ∀ i ∈ s, AtCenter P (l+1) (p i).raw.site)
    (hq : ∀ i ∈ s, (p i).Leads (q i)) (hb : 0 < b)
    (ht : 0 < t) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → sepFactor (q i).raw.site (q j).raw.site ≤ t)
    {K : ℝ} (h : Carried F (n+1) l k (many A g m (n+1) s (clean q)) K) :
    Carried F n (l+1) k (many A g m n s (clean p))
      (K + layerCost U C ε r * J^l * t * b^r) := by
  have hz (i) (hi : i ∈ s) : AtCenter P l (q i).raw.site := by
    rw [(hq i hi).1]
    exact (hp i hi).next
  have h₁ := h.add (replace_leaves d k hs hz hb ht hd)
  rw [add_sub_cancel, many_eq A g m _ (u := raw q) (v := fun i => seqOne A g m n 0 (clean p i))
    (fun i hi => (hq i hi).2.1)] at h₁
  have h₂ (Q) (hQ : Q ∈ (parts s).erase (singles s)) :
      Carried F (n+1) l k (many A g m (n+1) Q (seqGroup A g m n (clean p)))
        (J^l * (t * (fee U C r ^ r * b^r))) := by
    obtain ⟨hne,hQ⟩ := mem_erase.mp hQ
    have hy (i) (hi : i ∈ s) : parentMark P.L (p i).clean.site = (q i).raw.site := by
      rw [(p i).place,(hq i hi).1]
    obtain ⟨z,a,ha,hr,ha',hb',he,hc⟩ := partition_packets d n hQ hne hs.le
      (p := fun i => (p i).clean) (a := fun _ => b)
      (fun i hi => by rw [(p i).place]; exact hp i hi)
      (fun i _ => (p i).cleanReal) (fun _ _ => hb) (fun i hi => (hq i hi).2.2) ht
      (fun i hi j hj hij => by rw [hy i hi,hy j hj]; exact hd i hi j hj hij)
    rw [prod_const,hs] at hc
    change Carried _ _ _ _ (many _ _ _ _ Q
      (seqGroup A g m n (fun i => (p i).clean.seq))) _
    rw [← many_eq A g m _ he]
    exact (crude_bound d _ _ _ (part_ne hn hQ) ((fewer hQ hne).le.trans hs.le) ha hr ha' hb').mono
      (mul_le_mul_of_nonneg_left hc (pow_nonneg (crude_pos ..).le _))
  refine (advance_many d (u := clean p) (fun i _ => (p i).clean.before.admitted) h₁ h₂).mono ?_
  rw [sum_const,nsmul_eq_mul]
  have hJ := crude_pos U C r
  have hH := zero_lt_one.trans_le (fee_bounds U C r).1
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Point.count_parts hs.le))
    (by positivity))).trans_eq ?_
  unfold layerCost count
  ring

end
end ConformalQFT.Radial.Mark
