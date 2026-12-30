import ConformalQFT.SpinSharpBoundary

/-! The cut inequality. Double the interactions internal to the cut.
The component of the observation site must receive at least one
interaction from outside; marking one such interaction gives an upper
bound. Switching its inside endpoint gives the depleted correlation. -/

namespace ConformalQFT.Lattice.SpinSharp
open Finset Griffiths
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V] [Fintype V] {J : Bonds V} {A B T : Edges V}
    {D : Finset V} {x g u v : V}

def mixed (J : Bonds V) (A B T : Edges V) (f : Duo V → ℝ) :=
  mass J T (fun p => wt J (A \ B) p.1 * f p)

lemma mixed_nn (hj : ∀ e, 0 ≤ J e) (A B T : Edges V) {f : Duo V → ℝ} (hf : Good 1 f) :
    0 ≤ mixed J A B T f :=
  mass_nn hj T ((gw (MonoidHom.fst (Config V) (Config V)) hj (A \ B)).mul hf)

lemma mixed_sum (J : Bonds V) (hb : B ⊆ A) (f g : Config V → ℝ) :
    (∑ T ∈ B.powerset, mixed J A B T (fun p => f p.1 * g p.2)) = total J A f * total J B g := by
  have he (p : Config V) : wt J B p * wt J (A \ B) p = wt J A p :=
    (prod_union disjoint_sdiff_self_right).symm.trans (by rw [union_sdiff_of_subset hb]; rfl)
  unfold mixed mass
  rw [sum_comm]
  simp only [← sum_mul, expand]
  rw [Fintype.sum_prod_type, total, total, sum_mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
    dsimp only
    rw [← he p]
    ring

lemma mixed_cross (J : Bonds V) (hu : u ∈ part T x) (A B : Edges V) (g v : V) :
    mixed J A B T (fun p => edge p.1 (u,v) * left x g p) =
      mixed J A B T (fun p => left v g p * right x u p) := by
  unfold mixed mass
  refine sum_congr rfl fun p _ => ?_
  by_cases h : active J T p = 0
  · simp [h]
  simp only [← left_right J T p h hu, left, edge]
  ring

def marked (J : Bonds V) (A B T : Edges V) (x g u v : V) :=
  mixed J A B T (fun p => left v g p * right x u p)

omit [Fintype V] in
lemma wt_split (J : Bonds V) (hb : B ⊆ A) (p : Config V) :
    wt J (A \ B) p * Real.exp (∑ e ∈ B, J e * edge p e) = wt J A p := by
  unfold wt
  rw [Real.exp_sum, ← prod_union sdiff_disjoint, sdiff_union_of_subset hb]

private lemma exp_good (hj : ∀ e, 0 ≤ J e) (Y : Edges V) :
    Good (1 : Duo V) (fun p => ∑ e ∈ Y, J e * edge p.1 e) := by
  have he (e : V × V) : Good (1 : Duo V) (fun p => J e * edge p.1 e) := by
    unfold edge
    exact (Good.const (hj e)).mul (gl e.1 e.2)
  exact Good.sum Y _ he

private lemma mark_sum (hj : ∀ e, 0 ≤ J e) (hT : T ⊆ inside A D)
    (hx : x ∈ D) (hg : g ∉ D) :
    mixed J A (inside A D) T (left x g) ≤
      ∑ e ∈ (A \ inside A D).filter (fun e => e.1 ∈ part T x ∨ e.2 ∈ part T x),
        J e * mixed J A (inside A D) T (fun p => edge p.1 e * left x g p) := by
  let B := inside A D
  let Y := (A \ B).filter fun e => e.1 ∈ part T x ∨ e.2 ∈ part T x
  let R := (A \ B) \ Y
  let F (p : Duo V) := wt J R p.1 * left x g p
  let H (p : Duo V) := ∑ e ∈ Y, J e * edge p.1 e
  have hD : Sealed T D := fun e he =>
    iff_of_true (mem_inside.mp (hT he)).2.1 (mem_inside.mp (hT he)).2.2
  have hg' : g ∉ part T x := fun h => hg (mem_part.mp h D hD hx)
  have hz : mass J T F = 0 := by
    refine flip_zero J (sealed_part T x) fun p => ?_
    have hw : wt J R (turn (part T x) p.1) = wt J R p.1 := by
      refine prod_congr rfl fun e he => ?_
      have hd := mem_sdiff.mp he
      have hn : ¬(e.1 ∈ part T x ∨ e.2 ∈ part T x) :=
        fun h => hd.2 (mem_filter.mpr ⟨hd.1,h⟩)
      rw [turn_edge _ (iff_of_false (not_or.mp hn).1 (not_or.mp hn).2)]
    simp only [F, left, hw, turn_in _ (self_part T x), turn_out _ hg', neg_mul, mul_neg]
  have hH : Good 1 H := exp_good hj Y
  have hf : Good 1 F := (gw (MonoidHom.fst (Config V) (Config V)) hj R).mul (gl x g)
  have hpos := mass_nn hj T (hf.mul (good_excess hH))
  have he (p : Duo V) : wt J R p.1 * Real.exp (H p) = wt J (A \ B) p.1 :=
    wt_split J (A := A \ B) (B := Y) (filter_subset _ _) p.1
  have hid : mass J T (fun p => F p * (H p * Real.exp (H p) - (Real.exp (H p) - 1))) =
      (∑ e ∈ Y, J e * mixed J A B T (fun p => edge p.1 e * left x g p)) -
        mixed J A B T (left x g) + mass J T F := by
    unfold mixed mass
    simp only [mul_sum]
    rw [sum_comm (s := Y), ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have hsum : (∑ e ∈ Y, J e * (active J T p * (wt J (A \ B) p.1 *
        (edge p.1 e * left x g p)))) =
        H p * (active J T p * (wt J (A \ B) p.1 * left x g p)) := by
      unfold H
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [hsum, ← he p]
    unfold F
    ring
  rw [hid,hz,add_zero,sub_nonneg] at hpos
  exact hpos

def side (D : Finset V) (u v : V) (a : ℝ) := if u ∈ D ∧ v ∉ D then a else 0

private lemma mark_bound (hj : ∀ e, 0 ≤ J e) (hT : T ⊆ inside A D)
    (hx : x ∈ D) (hg : g ∉ D) :
    mixed J A (inside A D) T (left x g) ≤ ∑ e ∈ A, J e *
      (side D e.1 e.2 (marked J A (inside A D) T x g e.1 e.2) +
       side D e.2 e.1 (marked J A (inside A D) T x g e.2 e.1)) := by
  have sub : part T x ⊆ D := fun _ he => mem_part.mp he D (fun e h =>
    iff_of_true (mem_inside.mp (hT h)).2.1 (mem_inside.mp (hT h)).2.2) hx
  refine (mark_sum hj hT hx hg).trans ?_
  let Y := (A \ inside A D).filter fun e => e.1 ∈ part T x ∨ e.2 ∈ part T x
  have hs : Y ⊆ A := (filter_subset _ _).trans sdiff_subset
  have hn (a b : V) : 0 ≤ side D a b (marked J A (inside A D) T x g a b) := by
    unfold side
    split
    · exact mixed_nn hj _ _ _ ((gl _ _).mul (gr _ _))
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ =>
    mul_nonneg (hj e) (add_nonneg (hn e.1 e.2) (hn e.2 e.1))))
  refine sum_le_sum fun ⟨a,b⟩ he => mul_le_mul_of_nonneg_left ?_ (hj _)
  obtain ⟨he,ha⟩ := mem_filter.mp he
  obtain ⟨he,hne⟩ := mem_sdiff.mp he
  have hnot : ¬(a ∈ D ∧ b ∈ D) := fun h => hne (mem_inside.mpr ⟨he,h⟩)
  rcases ha with ha|hb
  · have hb : b ∉ D := fun h => hnot ⟨sub ha,h⟩
    simpa only [side, if_pos (show a ∈ D ∧ b ∉ D from ⟨sub ha,hb⟩), if_neg
      (show ¬(b ∈ D ∧ a ∉ D) from fun h => hb h.1), add_zero, marked] using
      (mixed_cross J ha A (inside A D) g b).le
  · have ha : a ∉ D := fun h => hnot ⟨h,sub hb⟩
    have eq (p : Config V) : edge p (a,b) = edge p (b,a) := mul_comm _ _
    simp only [eq, side, if_pos (show b ∈ D ∧ a ∉ D from ⟨sub hb,ha⟩),
      if_neg (show ¬(a ∈ D ∧ b ∉ D) from fun h => ha h.1), zero_add]
    exact (mixed_cross J hb A (inside A D) g a).le

lemma simon (hj : ∀ e, 0 ≤ J e) (A : Edges V) (hx : x ∈ D) (hg : g ∉ D) :
    corr J A x g ≤ ∑ e ∈ A, J e *
      (side D e.1 e.2 (corr J (inside A D) x e.1 * corr J A e.2 g) +
       side D e.2 e.1 (corr J (inside A D) x e.2 * corr J A e.1 g)) := by
  let B := inside A D
  let z := Z J A * Z J B
  have hp : 0 < z := mul_pos (zpos ..) (zpos ..)
  have hleft : (∑ T ∈ B.powerset, mixed J A B T (left x g)) = corr J A x g * z := by
    have h := mixed_sum J (inside_sub A D) (fun p => spin p x * spin p g) (fun _ => 1)
    simp only [mul_one] at h
    rw [show corr J A x g * z = total J A (fun p => spin p x * spin p g) * Z J B by
      rw [corr, show z = Z J A * Z J B from rfl, ← mul_assoc, div_mul_cancel₀ _ (zpos ..).ne']]
    simpa only [total, mul_one, Z, B] using! h
  have he (u v : V) :
      (∑ T ∈ B.powerset, side D u v (marked J A B T x g u v)) =
        side D u v (corr J B x u * corr J A v g) * z := by
    unfold side
    split_ifs
    · have h := mixed_sum J (inside_sub A D) (fun p => spin p v * spin p g)
        (fun p => spin p x * spin p u)
      change (∑ T ∈ B.powerset, mixed J A B T
        (fun p => (spin p.1 v * spin p.1 g) * (spin p.2 x * spin p.2 u))) = _
      rw [h]
      unfold z corr B
      have := zpos J A
      have := zpos J (inside A D)
      field_simp
    · simp
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← hleft, sum_mul]
  refine (sum_le_sum (fun T hT => mark_bound hj (mem_powerset.mp hT) hx hg)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum, sum_add_distrib, he, he, ← add_mul, mul_assoc]

end
end ConformalQFT.Lattice.SpinSharp
