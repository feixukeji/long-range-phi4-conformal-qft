import ConformalPhi4.UV.Bulk.Growth

/-! 场空间上的混合导数穿过参数积分。只要求标量可测，
积分的正则性由有限层 L∞ 论证单独给出。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Mixed
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Finset Blk} {F : Ω → Space X → ℂ} {j n : ℕ} {h : ℝ} {b : Ω → ℝ}
local notation "V" => Space X
local notation "q" => directionNorm 6 (show 2 ≤ 6 by decide) X

lemma measurable {G : Ω → ℝ → ℂ} {u : Ω → ℂ}
    (hm : ∀ t, AEStronglyMeasurable (fun ω => G ω t) μ)
    (hd : ∀ᵐ ω ∂μ, HasDerivAt (G ω) (u ω) 0) : AEStronglyMeasurable u μ := by
  let r := fun k : ℕ => 1 / ((k:ℝ)+1)
  have ht : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun k =>
      (show (0:ℝ) < r k by unfold r; positivity).ne'⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k ω => (r k)⁻¹ • (G ω (0 + r k) - G ω 0))
    (fun k => ((hm (0+r k)).sub (hm 0)).const_smul (r k)⁻¹)
    (hd.mono fun ω hw => hw.tendsto_slope_zero.comp ht)

lemma translate {f : Space X → ℂ} (hs : ContDiff ℝ 9 f)
    (hj : j < 9) (x : V) (v : Fin (j+1) → V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (x+s • v 0) (Fin.tail v))
      (iteratedFDeriv ℝ (j+1) f (x+t • v 0) v) t := by
  have e : Fin.cons (v 0) (Fin.tail v) = v := by
    ext i : 1; cases i using Fin.cases <;> simp [Fin.tail]
  simpa only [e] using translated_derivative hs hj x (v 0) (Fin.tail v) t

lemma meas (hm : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ)
    (hs : ∀ᵐ ω ∂μ, ContDiff ℝ 9 (F ω)) (hj : j ≤ 9) (x : V) (v : Fin j → V) :
    AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ j (F ω) x v) μ := by
  induction j generalizing x with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hm x
  | succ j ih =>
    refine measurable (G := fun ω s => iteratedFDeriv ℝ j (F ω) (x+s • v 0) (Fin.tail v))
      (fun _ => ih (by omega) _ _) ?_
    filter_upwards [hs] with ω hω
    simpa only [zero_smul,add_zero] using translate hω hj x v 0

structure Control (μ : Measure Ω) (h : ℝ) (n : ℕ) (b : Ω → ℝ) (F : Ω → V → ℂ) : Prop where
  int : Integrable b μ
  pos : ∀ᵐ ω ∂μ, 0 ≤ b ω
  meas : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ
  reg : ∀ᵐ ω ∂μ, Regular (F ω)
  bound : ∀ᵐ ω ∂μ, ∀ x, fieldJet h (F ω) x ≤ ENNReal.ofReal (b ω * size x ^ n)

def coeff (h : ℝ) (j : ℕ) := (h^j / (j.factorial:ℝ))⁻¹

lemma bound {a : ℝ} {f : Space X → ℂ} {x : Space X}
    (hh : 0 < h) (ha : 0 ≤ a) (hb : fieldJet h f x ≤ ENNReal.ofReal a)
    (hj : j ≤ 9) {v : Fin j → V} (hv : ∀ i, q (v i) ≤ 1) :
    ‖iteratedFDeriv ℝ j f x v‖ ≤ coeff h j * a :=
  (ENNReal.ofReal_le_ofReal_iff (by unfold coeff; positivity)).mp
    ((sharp_eval_le _ v hv).trans (sharp_le_of_fieldJet hh hb hj))

lemma Control.value (H : Control μ h n b F) (hh : 0 < h) (hj : j ≤ 9)
    (x : V) (v : Fin j → V) (hv : ∀ i, q (v i) ≤ 1) :
    Integrable (fun ω => iteratedFDeriv ℝ j (F ω) x v) μ := by
  refine ((H.int.mul_const (size x ^ n)).const_mul (coeff h j)).mono'
    (Mixed.meas H.meas (H.reg.mono fun _ => smooth_of_reg) hj x v) ?_
  filter_upwards [H.pos,H.bound] with ω hp hb
  exact Mixed.bound hh (mul_nonneg hp (pow_nonneg (size_pos _).le _)) (hb x) hj hv

def avg (μ : Measure Ω) (F : Ω → V → ℂ) (x : V) := ∫ ω, F ω x ∂μ

lemma Control.interchange (H : Control μ h n b F) (hh : 0 < h) (hf : ContDiff ℝ 9 (avg μ F))
    (hj : j ≤ 9) (x : V) (v : Fin j → V) (hv : ∀ i, q (v i) ≤ 1) :
    iteratedFDeriv ℝ j (avg μ F) x v = ∫ ω, iteratedFDeriv ℝ j (F ω) x v ∂μ := by
  induction j generalizing x with
  | zero => simp [avg]
  | succ j ih =>
    let m := (size x + 1)^n
    let G := fun (s : ℝ) ω => iteratedFDeriv ℝ j (F ω) (x+s • v 0) (Fin.tail v)
    let D := fun (s : ℝ) ω => iteratedFDeriv ℝ (j+1) (F ω) (x+s • v 0) v
    have hi (s) : Integrable (G s) μ :=
      H.value hh (by omega : j ≤ 9) _ _ (fun i => hv i.succ)
    have hd (s) : Integrable (D s) μ := H.value hh hj _ _ hv
    have hu : ∀ᵐ ω ∂μ, ∀ s ∈ Metric.ball (0:ℝ) 1, ‖D s ω‖ ≤ coeff h (j+1)*(b ω*m) := by
      filter_upwards [H.pos,H.bound] with ω hp hb s hs
      have hv' : size (x+s • v 0) ≤ size x + 1 := by
        rw [Metric.mem_ball,dist_zero_right] at hs
        have hx := map_add_le_add q x (s • v 0)
        rw [map_smul_eq_mul] at hx
        unfold size
        linarith only [hx,mul_le_one₀ hs.le (apply_nonneg _ _) (hv 0)]
      exact (Mixed.bound hh (mul_nonneg hp (pow_nonneg (size_pos _).le _)) (hb _) hj hv).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (size_pos _).le hv' n) hp) (by unfold coeff; positivity))
    have hd' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := D)
      (Metric.ball_mem_nhds (0:ℝ) one_pos)
      (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi 0)
      (hd 0).aestronglyMeasurable hu ((H.int.mul_const m).const_mul _)
      (H.reg.mono fun ω hw s _ => translate (smooth_of_reg hw) hj x v s)
    have he : (fun s => ∫ ω, G s ω ∂μ) =
        fun s : ℝ => iteratedFDeriv ℝ j (avg μ F) (x+s • v 0) (Fin.tail v) :=
      funext fun s => (ih (by omega) _ _ (fun i => hv i.succ)).symm
    have hh' := hd'.2
    rw [he] at hh'
    simpa only [D,zero_smul,add_zero] using (translate hf hj x v 0).unique hh'

theorem Control.jet (H : Control μ h n b F) (hh : 0 < h) (hf : Regular (avg μ F))
    (x : V) :
    fieldJet h (avg μ F) x ≤ ENNReal.ofReal (10*(∫ ω, b ω ∂μ) * size x ^ n) := by
  have he : ENNReal.ofReal (10*(∫ ω, b ω ∂μ) * size x ^ n) =
      ∑ _j ∈ range 10, ENNReal.ofReal ((∫ ω, b ω ∂μ) * size x ^ n) := by
    rw [mul_assoc,ENNReal.ofReal_mul (by norm_num),sum_const,nsmul_eq_mul]
    norm_num
  rw [he]
  unfold fieldJet activityJet
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  let u := fun i => (v i).val
  have hv (i) : q (u i) ≤ 1 := (v i).property
  rw [H.interchange hh (smooth_of_reg hf) hj' x u hv,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hi := (H.int.mul_const (size x^n)).const_mul (coeff h j)
  have hb := norm_integral_le_of_norm_le (f := fun ω => iteratedFDeriv ℝ j (F ω) x u) hi
    (by
      filter_upwards [H.pos,H.bound] with ω hp hb
      exact Mixed.bound hh (mul_nonneg hp (pow_nonneg (size_pos _).le _)) (hb x) hj' hv)
  rw [integral_const_mul,integral_mul_const] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ h^j / (j.factorial:ℝ))).trans_eq ?_
  unfold coeff
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem average_pair {G : Ω → Space X → ℂ} {d : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (hi : Integrable b μ)
    (hf : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ)
    (hg : ∀ x, AEStronglyMeasurable (fun ω => G ω x) μ)
    (rf : Regular (avg μ F)) (rg : Regular (avg μ G))
    (hc : ∀ᵐ ω ∂μ, ∀ x, JetPair h d (b ω * size x ^ n) x (F ω) (G ω)) (φ : Space X) :
    JetPair h d (10 * (∫ ω, b ω ∂μ) * size φ ^ n) φ (avg μ F) (avg μ G) := by
  have hp : ∀ᵐ ω ∂μ, 0 ≤ b ω := hc.mono fun ω hw =>
    nonneg_of_mul_nonneg_left (hw 0).pos (pow_pos (size_pos _) _)
  have a : Control μ h n b F := ⟨hi,hp,hf,hc.mono fun ω hw => (hw 0).left,
    hc.mono fun ω hw x => (hw x).fst⟩
  have c : Control μ h n b G := ⟨hi,hp,hg,hc.mono fun ω hw => (hw 0).right,
    hc.mono fun ω hw x => (hw x).snd⟩
  have e : Control μ h n (fun ω => b ω*d) (fun ω => F ω - G ω) := by
    refine ⟨hi.mul_const d,hp.mono (fun _ h => mul_nonneg h hd),fun x => (hf x).sub (hg x),
      hc.mono (fun ω hw => (hw 0).left.sub (hw 0).right),hc.mono fun ω hw x => ?_⟩
    rw [mul_right_comm]; exact (hw x).gap
  have he : avg μ F - avg μ G = avg μ (fun ω => F ω - G ω) := by
    funext y
    have aux {J : Ω → Space X → ℂ} (H : Control μ h n b J) : Integrable (fun ω => J ω y) μ := by
      simpa only [iteratedFDeriv_zero_apply] using H.value hh (Nat.zero_le 9) y Fin.elim0
        (fun i => Fin.elim0 i)
    exact (integral_sub (aux a) (aux c)).symm
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg_of_ae hp))
    (pow_nonneg (size_pos _).le _),rf,rg,a.jet hh rf φ,c.jet hh rg φ,?_⟩
  have hr : Regular (avg μ F - avg μ G) := rf.sub rg
  rw [he] at hr ⊢
  exact (e.jet hh hr φ).trans_eq (by rw [integral_mul_const]; congr 1; ring)

end Mixed

end
end ConformalPhi4.Flow.FC.UV.Bulk
