import ConformalPhi4.Point.Stage

/-! 一次同步估计普通读数和仅有一根发生变化的两个读数之差。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {n l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}

variable {p q : ι → Stage A}

def others (s : Finset ι) (p : ι → Stage A) (i : ι) : Set Blk :=
  {z | ∃ j ∈ s, j ≠ i ∧ ∃ b, (p j).site b = z}

structure Ready (g m : ℝ) (r n l : ℕ) (t : ℝ) (s : Finset ι) (p : ι → Stage A) : Prop where
  fits : ∀ i ∈ s, Stage.Fit g m r n l t (others s p i) (p i)
  unique : ∀ i ∈ s, ∀ j ∈ s, (p i).diff = true → (p j).diff = true → i = j

def changed (s : Finset ι) (p : ι → Stage A) := ∃ i ∈ s, (p i).diff = true
def later (s : Finset ι) (p : ι → Stage A) := ∃ i ∈ s, (p i).after = true
def total (s : Finset ι) (p : ι → Stage A) := ∏ i ∈ s, (p i).price
def toll (s : Finset ι) (p : ι → Stage A) := ∑ i ∈ s, (p i).used
def balance (s : Finset ι) (p : ι → Stage A) := ∑ i ∈ s, (p i).left

def readPair (c : Prop) (f : Bool → ℂ) := if c then f true - f false else f true

lemma contrast_add (c : Prop) (f h : Bool → ℂ) :
    readPair c (fun z => f z + h z) = readPair c f + readPair c h := by
  unfold readPair
  split <;> ring

lemma contrast_sub (c : Prop) (f h : Bool → ℂ) :
    readPair c (fun z => f z - h z) = readPair c f - readPair c h := by
  unfold readPair
  split <;> ring

lemma contrast_mul (c : Prop) (z : ℂ) (f : Bool → ℂ) :
    readPair c (fun b => z * f b) = z * readPair c f := by
  unfold readPair
  split <;> simp only [mul_sub]

omit [DecidableEq ι] in
lemma contrast_sum (c : Prop) (s : Finset ι) (f : ι → Bool → ℂ) :
    readPair c (fun b => ∑ j ∈ s, f j b) = ∑ j ∈ s, readPair c (f j) := by
  by_cases h : c <;> simp [readPair,h,sum_sub_distrib]

lemma contrast_le (c : Prop) {f : Bool → ℂ} (h : ∀ b, ‖f b‖ ≤ a) : ‖readPair c f‖ ≤ 2*a := by
  rw [readPair,two_mul]
  split
  · exact (norm_sub_le ..).trans (add_le_add (h true) (h false))
  exact (h true).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (h false)))

def due (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (s : Finset ι)
    (p : ι → Stage A) (u : ι → Prop) :=
  readPair (changed s p) fun b => readMany A g m n l s (fun j => ((p j).select (u j) b).seq)

def emitted (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (s : Finset ι) (p : ι → Stage A) :=
  readPair (later s p) fun b => readMany A g m n l s (fun j => ((p j).out b).seq)

def Estimate (A : D.Dynamics P ε) (g m : ℝ) (r k : ℕ) (K : ℝ) :=
  ∀ {κ : Type} [DecidableEq κ] {s : Finset κ} {p : κ → Stage A} {n l : ℕ} {t : ℝ},
    s.card < k → (s.card : ℝ) * loss r ≤ t → t ≤ 1 → Ready g m r n l t s p →
    ∀ u, ‖due A g m n l s p u‖ ≤ K * total s p

omit [DecidableEq ι]
namespace Ready
variable (h : Ready g m r n l t s p)
include h
lemma valid (hi : i ∈ s) : Stage.Valid g m n t (p i) := (h.fits i hi).valid
lemma price_pos (hi : i ∈ s) : 0 < (p i).price := (h.valid hi).positive
lemma used_pos (hi : i ∈ s) : 0 < (p i).used := (h.valid hi).active
lemma used_le (hi : i ∈ s) : (p i).used ≤ 1 := (h.valid hi).enough.trans (h.valid hi).cap
lemma total_pos : 0 < total s p := prod_pos fun _ hi => h.price_pos hi
lemma toll_nn : 0 ≤ toll s p := sum_nonneg fun _ hi => (h.used_pos hi).le
lemma toll_le : toll s p ≤ balance s p := sum_le_sum fun _ hi => (h.valid hi).enough
lemma balance_le : balance s p ≤ s.card := by
  simpa [balance] using sum_le_sum (s := s) (fun _ hi => (h.valid hi).cap)
lemma pay (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) (b c : Bool) :
    (p i).cost ≤ (p i).price * (p i).used *
      stretch r (separation ((p i).site b) ((p j).site c)) :=
  (h.fits i hi).protected b _ ⟨j,hj,hne,c,rfl⟩

lemma fixed (hi : i ∈ s) (hd : (p i).diff = true) (hj : j ∈ s) (hne : j ≠ i) :
    (p j).diff = false :=
  Bool.eq_false_iff.mpr fun h' => hne (h.unique j hj i hi h' hd)
end Ready

structure Advance (g m : ℝ) (n : ℕ) (s : Finset ι) (p q : ι → Stage A) : Prop where
  next : ∀ i ∈ s, Stage.Next g m n (p i) (q i)

theorem next_ready (h : Ready g m r n (l+1) t s p) :
    ∃ q, Advance g m n s p q ∧ Ready g m r (n+1) l 1 s q := by
  have hex (i : ι) : ∃ q, i ∈ s → Stage.Next g m n (p i) q ∧
      Stage.Fit g m r (n+1) l 1 (parentMark P.L '' others s p i) q := by
    by_cases hi : i ∈ s
    · obtain ⟨q,hq,hf⟩ := (h.fits i hi).next
      exact ⟨q,fun _ => ⟨hq,hf⟩⟩
    exact ⟨p i,fun h => (hi h).elim⟩
  choose q hq hf using hex
  refine ⟨q,⟨hq⟩,fun i hi => (hf i hi).mono le_rfl ?_,?_⟩
  · rintro z ⟨j,hj,hne,b,rfl⟩
    exact ⟨(p j).site b,⟨j,hj,hne,b,rfl⟩,((hq j hj).place b).symm⟩
  intro i hi j hj h₁ h₂
  rw [(hq i hi).diff] at h₁
  rw [(hq j hj).diff] at h₂
  exact h.unique i hi j hj ((h.valid hi).after_le h₁) ((h.valid hj).after_le h₂)

namespace Advance
variable (h : Advance g m n s p q)
include h
lemma change : later s p = changed s q := propext
  ⟨fun ⟨i,hi,hv⟩ => ⟨i,hi,(h.next i hi).diff.trans hv⟩,
    fun ⟨i,hi,hv⟩ => ⟨i,hi,(h.next i hi).diff.symm.trans hv⟩⟩
lemma total_eq : total s q = total s p := prod_congr rfl fun i hi => (h.next i hi).price
lemma expense : toll s p + balance s q ≤ balance s p := by
  rw [toll,balance,← sum_add_distrib]
  exact sum_le_sum fun i hi => (h.next i hi).budget
end Advance

end
end ConformalPhi4.Point
