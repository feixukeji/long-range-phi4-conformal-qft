import ConformalPhi4.Point.Roster
import ConformalPhi4.Point.Carry

/-! 降阶以后，未参与的每一根的其余锚块只是原集合的子集。
差分根若幸存，合并读数仍取差。若已并入某一新根，则可分开估计。 -/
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
variable {p q : ι → Stage A} {ν : Limit.Law} (d : Limit.PointCase F U ν)

variable {κ : Type} {e : Finset κ} {z : κ → Stage A} {k : κ → ι} {K : ℝ}

def From (g m : ℝ) (r n l : ℕ) (t : ℝ) (x w : Stage A) :=
  w = x ∨ (w.diff = false ∧ Stage.Fit g m r n l t Set.univ w ∧
    ∀ b, ∃ c, w.site b = x.site c)

namespace From
variable {x w : Stage A} (h : From g m r n l t x w)
include h
lemma site (b : Bool) : ∃ c, w.site b = x.site c := by
  rcases h with rfl|h
  · exact ⟨b,rfl⟩
  exact h.2.2 b

lemma same (hw : w.diff = true) : w = x :=
  h.resolve_right fun h' => Bool.false_ne_true (h'.1.symm.trans hw)
end From

omit [DecidableEq ι] in
theorem Ready.regroup (h : Ready g m r n l t s p) (hab : a ≤ t)
    (hk : ∀ i ∈ e, k i ∈ s) (hin : Set.InjOn k e)
    (hz : ∀ i ∈ e, From g m r n l a (p (k i)) (z i)) :
    Ready g m r n l a e z ∧ (changed e z → changed s p) := by
  have hdiff (i) (hi : i ∈ e) (hd : (z i).diff = true) : (p (k i)).diff = true := by
    rwa [← (hz i hi).same hd]
  refine ⟨⟨fun i hi => ?_,fun i hi j hj h₁ h₂ =>
      hin hi hj (h.unique _ (hk i hi) _ (hk j hj) (hdiff i hi h₁) (hdiff j hj h₂))⟩,?_⟩
  · rcases hz i hi with he|hu
    · rw [he]
      refine (h.fits _ (hk i hi)).mono hab ?_
      rintro x ⟨j,hj,hji,b,rfl⟩
      obtain ⟨c,hc⟩ := (hz j hj).site b
      exact ⟨k j,hk _ hj,fun h' => hji (hin hj hi h'),c,hc.symm⟩
    exact hu.2.1.mono le_rfl (Set.subset_univ _)
  rintro ⟨i,hi,hd⟩
  exact ⟨k i,hk _ hi,hdiff _ hi hd⟩

omit [DecidableEq ι] in
lemma Ready.restrict (h : Ready g m r n l t s p) {e : Finset ι} (he : e ⊆ s) :
    Ready g m r n l t e p :=
  (h.regroup (k := id) le_rfl (fun _ h => he h) Function.injective_id.injOn
    (fun _ _ => Or.inl rfl)).1

omit [DecidableEq ι] in
lemma Ready.survivor (h : Ready g m r n l t s p) (hk : ∀ i ∈ e, k i ∈ s)
    (hz : ∀ i ∈ e, From g m r n l a (p (k i)) (z i))
    (he : changed e z) (hi : i ∈ s) (hne : ∀ j ∈ e, z j = p (k j) → i ≠ k j) :
    (p i).diff = false := by
  obtain ⟨j,hj,hd⟩ := he
  have heq := (hz j hj).same hd
  rw [heq] at hd
  exact h.fixed (hk _ hj) hd hi (hne _ hj heq)

lemma contrast_bound {f : Bool → ℂ} {c : Prop} (ha : 0 ≤ a)
    (h : ∀ b, ‖readPair c f‖ ≤ a ∨ ‖f b‖ ≤ a) :
    ‖readPair c f‖ ≤ 2*a := by
  by_cases hh : ‖readPair c f‖ ≤ a
  · exact hh.trans (le_mul_of_one_le_left ha one_le_two)
  exact contrast_le c fun b => (h b).resolve_left hh

theorem Estimate.rebuild [DecidableEq κ] {k : ℕ} (ih : Estimate A g m r k K) (hK : 0 ≤ K)
    (hn : e.card < k) (ht : (e.card:ℝ) * loss r ≤ t) (ht' : t ≤ 1)
    {c : Prop} {f : Bool → ℂ} (ha : 0 ≤ a)
    (h : ∀ b₀, ∃ (z : κ → Stage A) (u : κ → Prop),
      Ready g m r n l t e z ∧ total e z ≤ a ∧ (changed e z → c) ∧
      ∀ b, (changed e z ∨ b = b₀) →
        readMany A g m n l e (fun j => ((z j).select (u j) b).seq) = f b) :
    ‖readPair c f‖ ≤ 2 * (K * a) := by
  refine contrast_bound (mul_nonneg hK ha) fun b₀ => ?_
  obtain ⟨z,u,hz,hp,hc,hv⟩ := h b₀
  have hh := (ih hn ht ht' hz u).trans (mul_le_mul_of_nonneg_left hp hK)
  by_cases he : changed e z
  · left
    rw [due,readPair,if_pos he,hv _ (.inl he),hv _ (.inl he)] at hh
    rwa [readPair,if_pos (hc he)]
  right
  rw [due,readPair,if_neg he] at hh
  rw [← hv b₀ (.inr rfl)]
  cases b₀
  · refine le_trans (le_of_eq (congrArg norm (readMany_on _ _ _ _ _ ?_))) hh
    exact fun j hj => congrArg Packet.seq ((hz.valid hj).select_eq
      (Bool.eq_false_iff.mpr (fun hd => he ⟨j,hj,hd⟩)) _).symm
  exact hh

end
end ConformalPhi4.Point
