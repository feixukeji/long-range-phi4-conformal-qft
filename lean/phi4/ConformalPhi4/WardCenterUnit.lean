import ConformalPhi4.WardCenterChange

/-! Replace a single-block projected weight by the next canonical unit. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Wick
variable (H : A.Critical g m) (hr : A.WickReady)
  (j : Power) {z : E3} (hy : y.lev = 0) (hz : z ∈ cube y.pos)

abbrev Pure (A : D.Dynamics P ε) (y : Blk)
    (v : ∀ l : Blk, BMS.Field A.S.rg.σ A.S.rg.hσ {l} → ℂ) :=
  BMS.Unit.pureWeight v {y}

lemma pure_at {v : ∀ l : Blk, BMS.Field A.S.rg.σ A.S.rg.hσ {l} → ℂ} :
    A.Pure y v {y} = v y := by
  funext φ
  rw [Pure,BMS.Unit.pureWeight,if_pos rfl,prod_singleton,BMS.Unit.cell,dif_pos (mem_singleton_self _)]
  rfl

lemma pure_off {v : ∀ l : Blk, BMS.Field A.S.rg.σ A.S.rg.hσ {l} → ℂ} {X : Finset Blk}
    (hX : X ≠ {y}) : A.Pure y v X = fun _ => 0 := funext fun _ => if_neg hX

include H hr hy in
theorem Critical.pre_good (k : ℕ) :
    BMS.Unit.Good {y} A.S.rg.h A.S.rg.t (A.preWeight g m k) := by
  intro l hl
  rw [mem_singleton] at hl
  subst l
  have hs := H.pre_stable hr hy k
  have ht := A.trace_bound (X := {y}) (i := 0) (by simpa using hy)
  refine ⟨(ht.potential_regular MeasurableSet.univ _ _ _).neg.exp,fun φ =>
    ⟨Joint.cap A.S.pos hs φ,?_⟩⟩
  exact (star_stable hs φ).trans_eq (by rw [card_singleton,pow_one])

lemma pure_size {v : ∀ l : Blk, BMS.Field A.S.rg.σ A.S.rg.hσ {l} → ℂ}
    (h : BMS.Unit.Good {y} A.S.rg.h A.S.rg.t v)
    {w : A.V y} (hw : w.val = A.Pure y v) :
    ε * Anchored.size w ≤ (P.L:ℝ)^5 * 2 := by
  have he := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  refine (mul_le_of_le_one_left (apply_nonneg _ _) he).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [Anchored.size_eq,hw,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
  have hf := BMS.Unit.pure_cost (L := P.L) h A.radius_pos.le (.inl rfl)
    (q := some P.κ) (by simpa using P.κp.le)
  simp only [polymerWeight,zero_mul,Real.rpow_zero,one_mul,card_singleton,pow_one,mul_one] at hf
  exact hf

def settlePrice (P : Plan N) :=
  (P.L:ℝ)^5 * (2^8 * (432 * ((P.CL+P.A)*P.A^2))) + (P.L:ℝ)^5 * (2^8 * 2)

lemma settle_pos (P : Plan N) : 0 < settlePrice P := by
  have hL := zero_lt_one.trans P.L1
  have hc := P.Cp
  have ha := P.Ap
  unfold settlePrice; positivity

lemma settle_cost (hs : UnitsSmall P ε) {u v : A.V y}
    (hf : ENNReal.ofReal (Anchored.size (u-v)) ≤ unitCost P {y} (unitField P ε))
    (ht : ENNReal.ofReal (Anchored.starNorm (u-v)) ≤ unitCost P {y} (unitStar P ε)) :
    A.combined (u-v) ≤ settlePrice P * ε := by
  have hL := zero_lt_one.trans P.L1
  have hc := P.Cp
  have ha := P.Ap
  have he := A.S.small.range.1
  have hl := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hp : ε^2 ≤ ε := by nlinarith
  have hw : polymerWeight P.L 0 {y} = ENNReal.ofReal ((P.L:ℝ)^5) := by simp [polymerWeight]
  have h (n a : ℝ) (hn : 0 ≤ n) (hh : ENNReal.ofReal a ≤ unitCost P {y} n) :
      a ≤ (P.L:ℝ)^5 * (2^8 * (432*n)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity)]
    simpa only [unitCost,hw] using hh
  unfold combined settlePrice
  rw [add_mul]
  apply max_le
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have ht' := h _ _ (by unfold unitStar; positivity) ht
    unfold unitStar at ht'
    linarith only [ht',mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (P.L:ℝ)^5 * ((P.CL+P.A)*P.A^2) by positivity)]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hf' := h _ _ (by unfold unitField; positivity) hf
    have hk : 432 * unitField P ε ≤ 2 := by linarith [hs.1]
    refine (mul_le_mul hp hf' (apply_nonneg _ _) he.le).trans ?_
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)) he.le


def unitSwap (P : Plan N) := settlePrice P + ((P.L:ℝ)^5 * changePrice P + 2 * ((P.L:ℝ)^5 * 2))

lemma unitSwap_pos (P : Plan N) : 0 < unitSwap P := by
  have h := settle_pos P
  have hc := changePrice_pos P
  unfold unitSwap; positivity

def IsUnit (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (u : A.V Δ₀) :=
  ∃ K : Family A, (fun X => (K X).toFun) = A.bulkInput g m k ∧
    u.val = BMS.Unit.mark P.L (A.physicalWeight g m k) K {Δ₀}

include H hr in
theorem Critical.center_unit (hu : UnitsSmall P ε) (k : ℕ) :
    ∃ u : A.V Δ₀, A.IsUnit g m k u ∧ u ∈ A.physical Δ₀ 1 := by
  obtain ⟨K,hK⟩ := H.represents k
  obtain ⟨u,_,he,_⟩ := H.unit_estimate hr.2.2 hu (single_poly P.L (y := Δ₀) rfl)
    (by simp) (mem_singleton_self _) hK
  exact ⟨u,⟨K,hK,he⟩,H.unit_mem hK he⟩

include H hr in
theorem Critical.change_unit (hs : UnitsSmall P ε) {u : A.V Δ₀}
    (hu : A.IsUnit g m (k+1) u) :
    ∃ w : A.V Δ₀, w.val = A.Pure Δ₀ (A.preWeight g m k) ∧
      A.combined (u-w) ≤ unitSwap P * ε := by
  obtain ⟨K,hK,he⟩ := hu
  have h₀ := single_poly P.L (i := 0) (y := Δ₀) rfl
  obtain ⟨u',v,hu',hv,hf,ht,_⟩ := H.unit_estimate hr.2.2 hs h₀
    (by simp) (mem_singleton_self _) hK
  have he' : u' = u := Subtype.ext (hu'.trans he.symm)
  subst u'
  have h₁ := settle_cost hs hf ht
  have h₂ := H.pre_good hr (y := Δ₀) rfl k
  let w : A.V Δ₀ := ⟨_,h₂.pure_anchored h₀ (mem_singleton_self _) A.radius_pos.le
    (zero_le_one.trans A.ref_one) P.κp.le⟩
  have hw : w.val = A.Pure Δ₀ (A.preWeight g m k) := rfl
  refine ⟨w,hw,?_⟩
  rw [unitSwap,add_mul]
  refine le_trans (le_of_eq (congrArg A.combined (show u-w = (u-v)+(v-w) by abel)))
    ((combined_add _ _).trans (add_le_add h₁ ?_))
  refine combined_single (changePrice_pos P).le (pure_size (H.physical_good hr.2.2 (k+1) h₀) hv)
    (pure_size h₂ hw) ?_ ?_
  · intro X hx
    rw [hv,hw]
    exact (pure_off (A := A) hx).trans (pure_off (A := A) hx).symm
  · rw [hv,hw]
    have hj : BMS.Unit.pureWeight (A.physicalWeight g m (k+1)) {Δ₀} {Δ₀} =
        A.physicalWeight g m (k+1) Δ₀ := pure_at (A := A)
    rw [hj,pure_at]
    exact H.gap_star hr rfl k

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
