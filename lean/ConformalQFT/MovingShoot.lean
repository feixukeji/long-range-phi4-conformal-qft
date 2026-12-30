import ConformalQFT.MovingCenter

/-! Shooting for a moving mass coordinate. Each step needs continuity
only on the initial values whose orbits have stayed in the box so far. -/

namespace ConformalQFT.Lattice.Moving
open Set Filter Topology

def stays (m : ℕ → ℝ → ℝ) (r : ℝ) (k : ℕ) (x : ℝ) := ∀ j ≤ k, |m j x| ≤ r

theorem stays_continuous {m : ℕ → ℝ → ℝ} {r B : ℝ}
    (h : ∀ k x y, stays m r k x → stays m r k y →
      |m (k+1) y - m (k+1) x| ≤ B^(k+1) * |y-x|) (k : ℕ) :
    ContinuousOn (m (k+1)) {x | stays m r k x} := by
  refine (LipschitzOnWith.of_dist_le' (K := B^(k+1)) ?_).continuousOn
  intro x hx y hy
  simpa only [Real.dist_eq] using h k y x hy hx

/-- Between the last hit of `-r` and the first subsequent hit of `r`,
the entire interval maps into the box. -/
private lemma crossing {a b r : ℝ} {f : ℝ → ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ -r) (hb : r ≤ f b) :
    ∃ u v, u ≤ v ∧ f u = -r ∧ f v = r ∧ Icc u v ⊆ Icc a b ∧ ∀ x ∈ Icc u v, |f x| ≤ r := by
  have hrr : -r ≤ r := neg_le_self hr.le
  have hleft : IsCompact {x ∈ Icc a b | f x = -r} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hf continuousOn_const)
      (fun _ hx => hx.1)
  obtain ⟨p,hp,hfp⟩ := intermediate_value_Icc hab hf
    (show -r ∈ Icc (f a) (f b) from ⟨ha,hrr.trans hb⟩)
  obtain ⟨u,⟨hu,hfu⟩,hmax⟩ := hleft.exists_isGreatest ⟨p,hp,hfp⟩
  have hu' := hf.mono (Icc_subset_Icc hu.1 le_rfl)
  have hright : IsCompact {x ∈ Icc u b | f x = r} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hu' continuousOn_const)
      (fun _ hx => hx.1)
  obtain ⟨q,hq,hfq⟩ := intermediate_value_Icc hu.2 hu'
    (show r ∈ Icc (f u) (f b) from ⟨hfu.trans_le hrr,hb⟩)
  obtain ⟨v,⟨hv,hfv⟩,hmin⟩ := hright.exists_isLeast ⟨q,hq,hfq⟩
  refine ⟨u,v,hv.1,hfu,hfv,Icc_subset_Icc hu.1 hv.2,fun x hx => abs_le.mpr ⟨?_,?_⟩⟩
  · by_contra! h
    obtain ⟨y,hy,he⟩ := intermediate_value_Ioc (hx.2.trans hv.2)
      (hu'.mono (Icc_subset_Icc hx.1 le_rfl))
      (show -r ∈ Ioc (f x) (f b) from ⟨h,hrr.trans hb⟩)
    exact (hx.1.trans_lt hy.1).not_ge
      (hmax ⟨⟨hu.1.trans (hx.1.trans hy.1.le),hy.2⟩,he⟩)
  · by_contra! h
    obtain ⟨y,hy,he⟩ := intermediate_value_Ico hx.1
      (hu'.mono (Icc_subset_Icc le_rfl (hx.2.trans hv.2)))
      (show r ∈ Ico (f u) (f x) from ⟨hfu.trans_le hrr,h⟩)
    exact (hy.2.trans_le hx.2).not_ge
      (hmin ⟨⟨hy.1,hy.2.le.trans (hx.2.trans hv.2)⟩,he⟩)

theorem shoot {m : ℕ → ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : ∀ x, m 0 x = x)
    (hcont : ∀ k, ContinuousOn (m (k+1)) {x | stays m r k x})
    (hleft : ∀ k x, stays m r k x → m k x = -r → m (k+1) x ≤ -r)
    (hright : ∀ k x, stays m r k x → m k x = r → r ≤ m (k+1) x) :
    ∃ x : ℝ, ∀ k, |m k x| ≤ r := by
  let S := fun k => {x | stays m r k x}
  have hzero : S 0 = Icc (-r) r := by
    ext x
    simp [S, stays, h₀, abs_le]
  have hsucc (k : ℕ) : S (k+1) = {x ∈ S k | |m (k+1) x| ≤ r} := by
    ext x
    constructor
    · exact fun hx => ⟨fun j hj => hx j (Nat.le_succ_of_le hj), hx _ le_rfl⟩
    · rintro ⟨hx,h⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact h
      · exact hx j (Nat.le_of_lt_succ hj)
  have hclosed (k : ℕ) : IsClosed (S k) := by
    induction k with
    | zero => rw [hzero]; exact isClosed_Icc
    | succ k ih =>
      rw [hsucc]
      exact ih.isClosed_le (hcont k).abs continuousOn_const
  have hinterval (k : ℕ) : ∃ a b, a ≤ b ∧ m k a = -r ∧ m k b = r ∧ Icc a b ⊆ S k := by
    induction k with
    | zero => exact ⟨-r,r,neg_le_self hr.le,h₀ _,h₀ _,hzero.symm.subset⟩
    | succ k ih =>
      obtain ⟨a,b,hab,ha,hb,hsub⟩ := ih
      obtain ⟨u,v,huv,hu,hv,hi,hbound⟩ := crossing hr hab ((hcont k).mono hsub)
        (hleft k a (hsub (left_mem_Icc.mpr hab)) ha)
        (hright k b (hsub (right_mem_Icc.mpr hab)) hb)
      refine ⟨u,v,huv,hu,hv,?_⟩
      rw [hsucc]
      exact fun x hx => ⟨hsub (hi hx), hbound x hx⟩
  have hne (k : ℕ) : (S k).Nonempty := by
    obtain ⟨a,b,hab,_,_,hsub⟩ := hinterval k
    exact ⟨a,hsub (left_mem_Icc.mpr hab)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun k _ h => fun j hj => h j (Nat.le_succ_of_le hj)) hne
    (by rw [hzero]; exact isCompact_Icc) hclosed
  exact ⟨x,fun k => (mem_iInter.mp hx k) k le_rfl⟩

end ConformalQFT.Lattice.Moving
