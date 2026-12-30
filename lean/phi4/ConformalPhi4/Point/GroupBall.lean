import ConformalPhi4.Point.GroupLine

/-! 布尔差分的无限格小球界。选定一个根，其余根只出现在
背景中。各方向独立定标后，估计中恢复每个输入的范数。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Classical Point.Labels
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m a b κ p : ℝ} {A : D.Dynamics P ε} {u v : Data A} {y : Blk}
  {ι : Type} [DecidableEq ι] {s : Finset ι} {U : PairPlan P} {i j : ℕ}

namespace ActivityBall

lemma coefficient {w : Finset ι → Data A} (hw : ∀ t ⊆ s, ActivityBall A i p κ (w t) b) :
    ActivityBall A i p κ (Point.Labels.coeff w s) (2^s.card*b) := by
  have he : Point.Labels.coeff w s = ∑ t ∈ s.powerset, ((-1:ℂ)^(s \ t).card) • w t := by
    unfold Point.Labels.coeff
    refine sum_congr rfl fun t _ => ?_
    funext X φ
    simp [zsmul_eq_mul]
  rw [he]
  have hh := ActivityBall.sum (s := s.powerset) (fun t ht =>
    (hw t (mem_powerset.mp ht)).smul ((-1:ℂ)^(s \ t).card))
  simpa only [norm_pow,norm_neg,norm_one,one_pow,one_mul,sum_const,nsmul_eq_mul,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat] using hh

end ActivityBall

lemma LineBound.sub (h : LineBound A y u) (h' : LineBound A y v) : LineBound A y (u-v) :=
  ⟨fun X hn φ => by simp only [Pi.sub_apply,h.support X hn,h'.support X hn,sub_zero],
   fun X => (h.regular X).sub (h'.regular X),
   fun X hn φ => by simp only [Pi.sub_apply,h.anchored X hn,h'.anchored X hn,sub_zero]⟩

lemma LineBound.coefficient {w : Finset ι → Data A} (hw : ∀ t ⊆ s, LineBound A y (w t)) :
    LineBound A y (Point.Labels.coeff w s) := by
  induction s using Finset.induction_on generalizing w with
  | empty => rw [coeff_empty]; exact hw _ subset_rfl
  | @insert i s hi ih =>
    rw [coeff_insert _ hi]
    exact ih fun t ht =>
      (hw _ (insert_subset_insert i ht)).sub (hw _ (ht.trans (subset_insert ..)))

def markValues {b : ι → Blk} (v : ∀ i, A.V (b i)) : ι → Data A := fun i => (v i).val

variable {b₀ : ι → Blk} (v₀ : ∀ i, A.V (b₀ i)) (n : ℕ) (R : U.Ready D ε)
  (H : A.Critical g m)

omit [DecidableEq ι] in
lemma corner_price (t : Finset ι) (z : ι → ℂ) :
    ActivityBall A 0 0 (2*P.κ) (corners 0 (scaled (markValues v₀) z) t)
      (∑ i ∈ t, ‖z i‖ * Anchored.size (v₀ i)) := by
  rw [corners,zero_add]
  exact ActivityBall.sum fun i _ => (ActivityBall.anchored (v₀ i)).smul (z i)

omit [DecidableEq ι] in
include R H in
lemma separate_step (s : Finset ι) : Separate (stepBase A g m n) 0 (markValues v₀) s := by
  intro i hi t ht hit z c
  exact (group_line R H (corner_price v₀ t z) (v₀ i) n).1 c

lemma rooted_mark {i : ι} (hi : i ∈ s) (u : ι → Data A) (g m : ℝ) (n : ℕ) :
    groupMark A g m n u s =
      Point.Labels.coeff (fun t => increment A g m n (∑ j ∈ t, u j) (u i)) (s.erase i) := by
  rw [groupMark,← insert_erase hi,mixed_insert _ _ _ (notMem_erase _ _)]
  simp only [corners,zero_add,increment,insert_erase hi]

include R H in
theorem group_root {i : ι} (hi : i ∈ s) :
    LineBound A (b₀ i) (groupMark A g m n (markValues v₀) s) := by
  rw [rooted_mark hi]
  refine LineBound.coefficient fun t _ => ?_
  have hu := ActivityBall.sum (s := t) (fun j _ => ActivityBall.anchored (v₀ j))
  exact (group_line R H hu (v₀ i) n).2.1

include R H in
theorem scaled_group {i : ι} (hi : i ∈ s) (z : ι → ℂ)
    (hz : ∀ t ⊆ s.erase i, (∑ j ∈ t, ‖z j‖ * Anchored.size (v₀ j)) ≤ U.β/4) :
    ActivityBall A 1 11 P.κ (groupMark A g m n (scaled (markValues v₀) z) s)
      (2^(s.erase i).card * (‖z i‖ * (markRate U * Anchored.size (v₀ i)))) := by
  rw [rooted_mark hi]
  refine ActivityBall.coefficient fun t ht => ?_
  have hc := corner_price v₀ t z
  rw [corners,zero_add] at hc
  obtain ⟨hl,hs,hb⟩ := group_line R H hc (v₀ i) n
  have hf : ActivityBall A 1 11 P.κ
      (increment A g m n (∑ j ∈ t, scaled (markValues v₀) z j) (v₀ i).val)
      (markRate U * Anchored.size (v₀ i)) :=
    ⟨mul_nonneg (markRate_pos _).le (apply_nonneg _ _),hs.support,hs.regular,hb (hz t ht)⟩
  have he : increment A g m n (∑ j ∈ t, scaled (markValues v₀) z j) (scaled (markValues v₀) z i) =
      z i • increment A g m n (∑ j ∈ t, scaled (markValues v₀) z j) (v₀ i).val := hl (z i)
  rw [he]
  exact hf.smul _

end
end ConformalPhi4.Volume
