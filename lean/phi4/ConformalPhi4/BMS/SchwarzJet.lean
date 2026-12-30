import ConformalPhi4.BMS.Schwarz
import ConformalPhi4.WardEntire

/-! 先在全场圆盘内证明各阶喷射的消失阶，再在各自的圆盘内
使用 Schwarz 引理。零场圆盘可以更大。 -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Vanish
open Flow Flow.FC Tiling Classical
open private directional_derivative interval_bound from ConformalPhi4.BMS.AnalyticJet
noncomputable section
set_option maxHeartbeats 1100000
variable {m n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {B R h r κ : ℝ}
local notation "V" => Field σ hσ X

lemma jet_vanish (hX : TraceBound σ hσ X) (hh : 0 < h) (hR : 0 < R)
    {F : ℂ → V → ℂ} (hf : EntireJet n F)
    (hb : ∀ z ∈ Metric.ball (0:ℂ) R, fieldNorm n h κ (F z) ≤ ENNReal.ofReal B)
    (hv : ∀ x, Vanish m (fun z => F z x))
    (x : V) (j : ℕ) (hj : j ≤ n) (v : Fin j → V) :
    Vanish m (fun z => iteratedFDeriv ℝ j (F z) x v) := by
  induction j generalizing x with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hv x
  | succ j ih =>
    let g (t : ℝ) (z : ℂ) := iteratedFDeriv ℝ j (F z) (x+t • v 0) (Fin.tail v)
    let Q (t : ℝ) (z : ℂ) := (t⁻¹:ℝ) • (g t z - g 0 z)
    have hg (t : ℝ) : Vanish m (g t) := ih _ (by omega) _
    have hd (t : ℝ) : Differentiable ℂ (g t) := hf.diff j (by omega) _ _
    obtain ⟨M,hM⟩ := interval_bound hX hh ENNReal.ofReal_ne_top hb x (v 0) hj v
    refine limit (l := 𝓝[≠] (0:ℝ)) (F := Q) hR (B := M) ?_ ?_ ?_ ?_
    · apply Eventually.of_forall
      intro t
      simp only [Q,Complex.real_smul]
      exact ((hg t).sub (hg 0)).mul _
    · apply Eventually.of_forall
      intro t
      simp only [Q,Complex.real_smul]
      exact (((hd t).sub (hd 0)).const_mul ((t⁻¹:ℝ):ℂ)).differentiableOn
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) one_pos)] with t ht ht' z hz
      have hu (s) := directional_derivative (hf.smooth z) hj x v s
      have hi := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := fun s => g s z) (fun s _ => (hu s).differentiableAt)
        (fun s hu' => by rw [(hu s).deriv]; exact hM z hz s hu')
        (by norm_num : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1) ht'
      rw [sub_zero] at hi
      rw [show Q t z = t⁻¹ • (g t z - g 0 z) from rfl,norm_smul,norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.mpr (show t ≠ 0 from ht)),mul_comm]
      exact hi
    · intro z _
      simpa only [zero_add,zero_smul,add_zero,Q,g] using
        (directional_derivative (hf.smooth z) hj x v 0).tendsto_slope_zero

lemma jet_probe {F : ℂ → V → ℂ} (hf : EntireJet n F)
    (hv : ∀ x j, j ≤ n → ∀ v, Vanish m (fun z => iteratedFDeriv ℝ j (F z) x v))
    (x : V) (r R : ℝ) :
    fieldJet n r (F 1) x ≤ probe m R (fun z => fieldJet n r (F z) x) := by
  let a (j : ℕ) := ENNReal.ofReal (r^j/j.factorial)
  let b (j : ℕ) (z : ℂ) := sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j (F z) x)
  refine le_trans ?_ (sum (m := m) (R := R) (range (n+1)) (fun j z => a j * b j z))
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine le_trans ?_ (scale (A := b j) (a j) ENNReal.ofReal_ne_top)
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine iSup_le fun v => ?_
  let u := fun i => (v i).val
  exact test (hv x j hj' u) (hf.diff j hj' x u).differentiableOn
    fun z _ => sharp_eval_le _ u (fun i => (v i).property)

lemma field_probe {F : ℂ → V → ℂ} (hf : EntireJet n F)
    (hv : ∀ x j, j ≤ n → ∀ v, Vanish m (fun z => iteratedFDeriv ℝ j (F z) x v))
    (h κ R : ℝ) :
    fieldNorm n h κ (F 1) ≤ probe m R (fun z => fieldNorm n h κ (F z)) := by
  refine iSup_le fun φ => ?_
  let c := (ENNReal.ofReal (largeReg κ φ))⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [div_eq_mul_inv,mul_comm]
  refine (mul_le_mul_of_nonneg_left (jet_probe hf hv φ h R) zero_le).trans
    ((scale c hc).trans (mono fun z _ => ?_))
  unfold c
  rw [mul_comm,← div_eq_mul_inv]
  exact le_iSup (fun ψ => fieldJet n h (F z) ψ / ENNReal.ofReal (largeReg κ ψ)) φ

theorem global_schwarz (hs : 4 ≤ σ) (hl : 1 ≤ L) (hh : 0 < h)
    {R₀ : ℝ} (hR : 1 < R) (hR₀ : 1 < R₀) (hB : 0 ≤ B)
    {F : ℂ → ∀ X : Finset Blk, Field σ hσ X → ℂ}
    (hf : ∀ X, IsPoly L 1 X → EntireJet n (fun z => F z X))
    (hv : ∀ X, IsPoly L 1 X → ∀ x, Vanish m (fun z => F z X x))
    (hb : ∀ z ∈ Metric.ball (0:ℂ) R, globalFieldNorm n L 1 0 h κ (F z) ≤ ENNReal.ofReal B)
    (hz : ∀ z ∈ Metric.ball (0:ℂ) R₀, globalZeroNorm n L 1 0 r (F z) ≤ ENNReal.ofReal B) :
    globalFieldNorm n L 1 0 h κ (F 1) ≤ ENNReal.ofReal (B / R^(m+1)) ∧
    globalZeroNorm n L 1 0 r (F 1) ≤ ENNReal.ofReal (B / R₀^(m+1)) := by
  have hj (X) (hx : IsPoly L 1 X) := jet_vanish (trace_bound_uniform hs) hh
    (zero_lt_one.trans hR) (hf X hx) (κ := κ) (B := B)
    (fun z h => (le_polymerNorm hl le_rfl hx _).trans (hb z h)) (hv X hx)
  exact ⟨(polymer L 1 0 (fun X hx => field_probe (hf X hx) (hj X hx) h κ R)).trans
    (bound hR hB hb), (polymer L 1 0 (fun X hx => jet_probe (hf X hx) (hj X hx) 0 r R₀)).trans
    (bound hR₀ hB hz)⟩

end
end ConformalPhi4.BMS.Order.Vanish
