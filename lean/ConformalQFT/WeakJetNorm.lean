import ConformalQFT.WeakActivity

/-! Passing a global bound to a limit of tested jets. Ultrafilter limits
exist in the compact space of extended nonnegative reals. Only finite
sums and multiplication by finite constants need to commute with them. -/
namespace ConformalQFT.Lattice.WeakJet
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800

variable {ι : Type} {U : Ultrafilter ι}

def lower (U : Ultrafilter ι) (x : ℝ≥0∞) (f : ι → ℝ≥0∞) :=
  x ≤ (U.map f).lim

namespace lower
variable {x b : ℝ≥0∞} {f g : ι → ℝ≥0∞}

lemma tends (U : Ultrafilter ι) (f : ι → ℝ≥0∞) :
    Tendsto f (U : Filter ι) (𝓝 (U.map f).lim) := (U.map f).le_nhds_lim

lemma of_limit (ht : Tendsto f (U : Filter ι) (𝓝 b)) (h : x ≤ b) : lower U x f :=
  h.trans_eq (tendsto_nhds_unique ht (tends U f))

lemma mono (h : lower U x f) (hg : ∀ i, f i ≤ g i) : lower U x g :=
  le_trans h (le_of_tendsto_of_tendsto (tends U f) (tends U g) (Eventually.of_forall hg))

lemma bound (h : lower U x f) (hf : ∀ᶠ i in (U : Filter ι), f i ≤ b) : x ≤ b :=
  le_trans h (le_of_tendsto (tends U f) hf)

lemma mul (h : lower U x f) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    lower U (c*x) (fun i => c*f i) :=
  of_limit (ENNReal.Tendsto.const_mul (tends U f) (Or.inr hc))
    (mul_le_mul_of_nonneg_left h zero_le)

lemma sum {α : Type} (S : Finset α) (a : α → ℝ≥0∞) (F : ι → α → ℝ≥0∞)
    (ha : ∀ j ∈ S, lower U (a j) (fun i => F i j)) :
    lower U (∑ j ∈ S, a j) (fun i => ∑ j ∈ S, F i j) := by
  exact of_limit (tendsto_finsetSum S fun j _ => tends U (fun i => F i j))
    (Finset.sum_le_sum ha)

lemma series {α : Type} (a : α → ℝ≥0∞) (F : ι → α → ℝ≥0∞)
    (ha : ∀ j, lower U (a j) (fun i => F i j)) :
    lower U (∑' j, a j) (fun i => ∑' j, F i j) := by
  rw [lower,ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun S => (sum S a F (fun j _ => ha j)).mono fun i => ENNReal.sum_le_tsum _

lemma sup {α : Type} (a : α → ℝ≥0∞) (F : ι → α → ℝ≥0∞)
    (ha : ∀ j, lower U (a j) (fun i => F i j)) :
    lower U (⨆ j, a j) (fun i => ⨆ j, F i j) :=
  iSup_le fun j => (ha j).mono fun i => le_iSup (F i) j

lemma polymers {L i : ℕ} {p : ℝ} (a : Finset Blk → ℝ≥0∞) (F : ι → Finset Blk → ℝ≥0∞)
    (ha : ∀ X, IsPoly L i X → lower U (a X) (fun k => F k X)) :
    lower U (polymerNorm L i p a) (fun k => polymerNorm L i p (F k)) := by
  unfold polymerNorm
  refine sup _ _ fun x => series _ _ fun X => ?_
  exact (ha X.val X.property.1).mul _ ENNReal.ofReal_ne_top

end lower

variable {X : Finset Blk}
local notation "V" => BMS.Field 6 (show 2 ≤ 6 by decide) X

theorem jet_norm {F : ι → V → ℂ} {f : V → ℂ} (hF : Converges (U : Filter ι) F f)
    (h : ℝ) (x : V) :
    lower U (fieldJet h f x) (fun i => BMS.Order.fieldJet 10 h (F i) x) := by
  have h₉ : lower U (fieldJet h f x) (fun i => BMS.Order.fieldJet 9 h (F i) x) := by
    unfold fieldJet activityJet BMS.Order.fieldJet
    refine lower.sum (Finset.range 10) _ _ fun j hj => lower.mul ?_ _ ENNReal.ofReal_ne_top
    unfold sharp
    refine lower.sup _ _ fun v => lower.of_limit ?_ le_rfl
    exact ENNReal.tendsto_ofReal (hF j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x
      (fun i => (v i).val)).norm
  exact h₉.mono fun i => Finset.sum_le_sum_of_subset
    (Finset.range_mono (by decide : 9+1 ≤ 10+1))

theorem field_norm {F : ι → V → ℂ} {f : V → ℂ} (hF : Converges (U : Filter ι) F f)
    (h κ : ℝ) : lower U (fieldNorm h κ f) (fun i => BMS.Order.fieldNorm 10 h κ (F i)) := by
  unfold fieldNorm BMS.Order.fieldNorm
  refine lower.sup _ _ fun x => ?_
  simp only [div_eq_mul_inv,mul_comm _ (ENNReal.ofReal (largeReg κ x))⁻¹]
  exact (jet_norm hF h x).mul _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (show 0 < largeReg κ x from Real.exp_pos _)).ne')

theorem global_norms {L : ℕ} {R : ι → RemainderData 6 (by decide)} {r : RemainderData 6 (by decide)}
    (hr : ∀ X, IsPoly L 0 X → Converges (U : Filter ι) (fun i => R i X) (r X))
    (h t κ : ℝ) :
    lower U (globalFieldNorm L 0 0 h κ r) (fun i => BMS.Order.globalFieldNorm 10 L 0 0 h κ (R i)) ∧
    lower U (globalZeroNorm L 0 0 t r) (fun i => BMS.Order.globalZeroNorm 10 L 0 0 t (R i)) :=
  ⟨lower.polymers (fun X => fieldNorm h κ (r X)) (fun i X => BMS.Order.fieldNorm 10 h κ (R i X))
    (fun X hx => field_norm (hr X hx) h κ),
   lower.polymers (fun X => zeroFieldNorm t (r X)) (fun i X => BMS.Order.zeroFieldNorm 10 t (R i X))
    (fun X hx => jet_norm (hr X hx) t 0)⟩

end
end ConformalQFT.Lattice.WeakJet
