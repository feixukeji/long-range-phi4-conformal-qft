import ConformalPhi4.WardTransfer

/-! The two reindexed outputs of a marked step and their norm bounds. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}

theorem rep_size (v : A.V y) :
    ENNReal.ofReal (Anchored.size v) = fieldSize A 0 (A.representative v) := by
  unfold fieldSize
  rw [rep_eq, Anchored.size_eq]

theorem rep_support (v : A.V y) :
    SupportedOnPolymers P.L 0 (fun X => A.representative v X) := by
  rw [rep_eq]
  exact (Anchored.spec v).support

theorem mix_nonneg (v : A.V y) : 0 ≤ A.mixInput v := by
  have h := P.cp
  have hn := N.hi_pos
  have he := A.S.small.range.1
  exact add_nonneg (apply_nonneg Anchored.starNorm v)
    (mul_nonneg (by unfold Plan.starCost; positivity) (apply_nonneg Anchored.size v))

theorem radius_pos (A : D.Dynamics P ε) : 0 < A.S.rg.h :=
  mul_pos P.cp (Real.rpow_pos_of_pos A.S.pos _)

theorem Critical.bulk_finite (H : A.Critical g m) (he : P.A*ε ≤ 1)
    {K : Family A} (hK : (fun X => (K X).toFun) = A.bulkInput g m k) :
    ∀ X, fieldNorm A.S.rg.h P.κ (K X) ≠ ⊤ := by
  apply supported_finite P.odd.pos
  · rw [hK]
    exact stepInputK_supported _ (H.adm k).support
  · rw [hK]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) (H.input_bounds he k).1

/-- The equality records the representative before any quotient by null activities. -/
structure Output (g m : ℝ) (k : ℕ) (v : A.V y) where
  K : Family A
  line : StepLine A.J.M P.odd (A.input g m k) K (A.representative v) y
  bulk : (fun X => (K X).toFun) = A.bulkInput g m k
  free : A.V (parentMark P.L y)
  main : A.V (parentMark P.L y)
  free_eq : free.val = relabelRemainder P.L 0 1 line.marked
  main_eq : main.val = relabelRemainder P.L 0 1 line.bare

def Output.Bounds {v : A.V y} (o : Output g m k v) (C B : ℝ) : Prop :=
  Anchored.size o.free ≤ C * Anchored.size v ∧
  Anchored.starNorm o.free ≤ C * A.mixInput v ∧
  Anchored.size (o.free - o.main) ≤ B * ε^(1/4:ℝ) * Anchored.size v ∧
  Anchored.starNorm (o.free - o.main) ≤ B * ε * A.mixInput v

private lemma to_real {x c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal c * ENNReal.ofReal a) : x ≤ c*a :=
  (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc ha)).mp (by rw [ENNReal.ofReal_mul hc]; exact h)

theorem Critical.output (H : A.Critical g m)
    (hf : D.MarkedBound P 10 ε C) (hr : D.RestBound P 10 ε B)
    (hC : 0 < C) (hB : 0 < B) (k : ℕ) (v : A.V y) :
    ∃ o : Output g m k v, o.Bounds C B := by
  have ht : starSize A 0 (A.representative v) ≠ ⊤ := by
    unfold starSize
    rw [rep_eq]
    exact (Anchored.spec v).star
  have hv := (rep_size v).symm.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨K,T,hK,hf₁,hf₂⟩ := hf A g m H k y _ (rep_support v) (rep_anchor v) hv ht
  obtain ⟨hr₁,hr₂⟩ := hr A g m H k y _ K T hK (rep_support v) (rep_anchor v) hv ht 10 le_rfl
  change globalFieldNorm _ _ _ _ _ _ ≤ ENNReal.ofReal C * fieldSize A 0 (A.representative v) at hf₁
  change globalZeroNorm _ _ _ _ _ ≤ ENNReal.ofReal C *
    (starSize A 0 (A.representative v) + ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) *
      fieldSize A 0 (A.representative v)) at hf₂
  rw [← rep_size] at hf₁ hr₁
  rw [← mix_eq] at hf₂ hr₂
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hb := T.bare_regular A.local_est P.κp.le A.alpha_nonneg A.radius_pos hd
    (rep_field v) (rep_anchor v)
  have hn (a b : ℝ) := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := a))
    (ENNReal.ofReal_ne_top (r := b))
  obtain ⟨w,hw,hw₁,hw₂⟩ := Anchored.transfer P.odd.pos T.marked (fun X _ => T.regular_marked X)
    (fun X _ => T.off X) (by norm_num : (0:ℝ) ≤ 10) (hn _ _) (hn _ _) hf₁ hf₂
  obtain ⟨r,hr',hr₁',hr₂'⟩ := Anchored.transfer P.odd.pos (T.marked - T.bare)
    (fun X hx => (T.regular_marked X).sub (hb X hx))
    (fun X hx hy φ => sub_eq_zero.mpr ((T.off X hy φ).trans (T.bare_off (rep_anchor v) X hx hy φ).symm))
    (by norm_num : (0:ℝ) ≤ 10) (hn _ _) (hn _ _) hr₁ hr₂
  have hm : (w-r).val = relabelRemainder P.L 0 1 T.bare := by
    change w.val - r.val = _
    rw [hw,hr']
    funext X x
    simp only [Pi.sub_apply,relabelRemainder]
    split <;> simp
  refine ⟨⟨K,T,hK,w,w-r,hw,hm⟩,?_⟩
  change Anchored.size w ≤ _ ∧ Anchored.starNorm w ≤ _ ∧
    Anchored.size (w-(w-r)) ≤ _ ∧ Anchored.starNorm (w-(w-r)) ≤ _
  rw [sub_sub_cancel]
  have he := A.S.small.range.1
  have hs := apply_nonneg Anchored.size v
  exact ⟨to_real hC.le hs hw₁,to_real hC.le (mix_nonneg v) hw₂,
    to_real (by positivity) hs hr₁',to_real (by positivity) (mix_nonneg v) hr₂'⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
