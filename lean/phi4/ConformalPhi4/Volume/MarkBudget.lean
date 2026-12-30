import ConformalPhi4.Volume.MarkStep
import ConformalPhi4.Volume.BulkTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A small numerical input on the original L^5 weight. The discount
depends on the marked norms only, not on the torus size. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

attribute [local irreducible] Dg
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε}

def threshold (P : Plan N) : ℝ :=
  1 / (200 * ((Dg P.L:ℝ)+1) * (loadFactor 12 ^ 8 + 1))

lemma threshold_pos (P : Plan N) : 0 < threshold P := by unfold threshold; positivity

def markBudget (P : Plan N) (d : ℝ) :=
  fluctBudget P.L ((P.L:ℝ)^5) 12 (P.CL*d^(1/4:ℝ)) (threshold P) (threshold P) 1 +
    2 * smallCost P.L ((P.L:ℝ)^5) (diskRate (P.cL*d⁻¹))

lemma markBudget_eventually (P : Plan N) : ∀ᶠ d in 𝓝[>] (0:ℝ), markBudget P d ≤ 1/27 := by
  let c := loadFactor 12 ^ 8
  let x := (Dg P.L:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hx : 0 ≤ x := Nat.cast_nonneg _
  let G := fun d : ℝ => x * (c * threshold P + threshold P + (P.L:ℝ)^5 * loadFactor 12 *
    (P.CL*d^(1/4:ℝ))) + 2 * smallCost P.L ((P.L:ℝ)^5) (10*4^8*((2/P.cL)*d))
  have hg : Continuous G := by
    unfold G smallCost
    fun_prop (disch := norm_num)
  have hl : G 0 < 1/27 := by
    have hh : x * (c*threshold P + threshold P) < 1/27 := by
      have he : threshold P = 1/(200*(x+1)*(c+1)) := rfl
      rw [he]
      field_simp
      nlinarith [mul_nonneg hx hc]
    simpa only [G,smallCost,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,add_zero] using hh
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hg.continuousAt.preimage_mem_nhds (ge_mem_nhds hl))]
    with d hd
  change G d ≤ 1/27 at hd
  unfold markBudget fluctBudget smallCost diskRate
  rw [inv_one,one_mul,div_mul_eq_div_div,div_inv_eq_mul]
  exact hd

lemma base_fixed (P : Plan N) : 1 * loadFactor 12 ^ 9 ≤ (P.L:ℝ)^5 := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have ht : loadFactor 12 ≤ 216 := by
    unfold loadFactor
    nlinarith [Real.exp_pos 1]
  rw [one_mul]
  refine (pow_le_pow_left₀ (zero_le_one.trans (load_one (by norm_num))) ht 9).trans ?_
  exact (by norm_num : (216:ℝ)^9 ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)

structure MarkRoom (A : D.Dynamics P ε) : Prop extends Room A where
  triple : Strong A (81*P.κ) (81*P.κ')
  bulk : bulkConstant P * ε^(1/2:ℝ) ≤ threshold P / 3
  step : markBudget P (D.center P.L ε) ≤ 1/27

theorem markRoom_eventually (h : Boosted P 27) (h' : Boosted P 81) (D : DCutoff) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P e, MarkRoom A := by
  have ht := (base_power 0 (1/2) (by norm_num) (bulkConstant P)).eventually
    (ge_mem_nhds (div_pos (threshold_pos P) (by norm_num : (0:ℝ)<3)))
  obtain ⟨d,hd,ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (markBudget_eventually P)
  filter_upwards [room_eventually h D,h'.strong D,ht,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hd P.Ap))] with e he hs hu hl A
  refine ⟨he A,hs A,by simpa using hu,ht' (show D.center P.L e ∈ Set.Ioo 0 d from ?_)⟩
  exact ⟨A.S.pos,A.S.range.2.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ P.Ap).mp hl)⟩

variable [NeZero P.L] {k : Pol (a*P.L) ℝ}

theorem marked_numerical (room : MarkRoom A) (ha : 29 ≤ a)
    (hs : Supported k) (hk : RootBound ((P.L:ℝ)^5) k (threshold P)) :
    RootBound ((P.L:ℝ)^5)
      (stepCost a P.L 12 (pCost A) (diskRate (diskRadius A)) k) (1/27) := by
  have hu : RootBound ((P.L:ℝ)^5) (shortPart k) (threshold P) := by
    apply hk.replace (by positivity) _ _ le_rfl
    · intro X; unfold shortPart; split <;> [exact hk.nonneg X;exact le_rfl]
    intro X; unfold shortPart; split <;> [exact le_rfl;exact hk.nonneg X]
  have hr : 0 ≤ diskRate (diskRadius A) := by
    have := zero_lt_one.trans room.disk
    unfold diskRate; positivity
  have hL : 180 ≤ P.L := by exact_mod_cast (show (180:ℝ) ≤ P.L by linarith [P.large])
  have h₀ := (threshold_pos P).le
  have hb : 27 * markBudget P (D.center P.L ε) ≤ 1 := by linarith [room.step]
  have hv := step_sum (by omega) P.odd hL (by norm_num) (pCost_pos A).le hr le_rfl
    (base_fixed P) hs hk h₀ h₀ hu hb
  exact hv.replace (by positivity) hv.nonneg (fun _ => le_rfl) room.step

end
end ConformalPhi4.Volume
