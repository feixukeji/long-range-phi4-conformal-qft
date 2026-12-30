import ConformalPhi4.Abstract.Interface
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Dichotomy Flow.FC

variable {L Δ ε : ℝ} {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma local_bound {f : Test} (hf : HasCompactSupport f) {σ : R3 → ℝ} (hs : Continuous σ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    (∀ x y, f x ≠ 0 → ‖x-y‖ ≤ 1 → |(σ x + σ y)/2| ≤ A) ∧ ∀ x, |f x| ≤ B := by
  have hc := hf.isCompact.add (isCompact_closedBall (0 : R3) 1)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨|A|, SchwartzMap.seminorm ℝ 0 0 f,abs_nonneg _,apply_nonneg _ _,?_,
    fun x => by simpa using SchwartzMap.norm_le_seminorm ℝ f x⟩
  intro x y hx hy
  have H (z : R3) (hz : ‖x-z‖ ≤ 1) : |σ z| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact hA z ⟨x,subset_tsupport f hx,z-x,by simpa [Metric.mem_closedBall,norm_sub_rev] using hz,
      by change x + (z-x) = z; rw [add_comm,sub_add_cancel]⟩
  have h₁ := H x (by simp)
  have h₂ := H y hy
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le (σ x) (σ y),le_abs_self A]

namespace OddInput
variable (o : OddInput X L Δ ε) (p : Range L Δ ε)
include p
theorem decay : L^Δ * (o.h+o.d) < 1 := by
  have hl := zero_lt_one.trans p.large
  refine (mul_le_mul_of_nonneg_left o.rem (Real.rpow_nonneg hl.le Δ)).trans_lt ?_
  rw [← Real.rpow_add hl]
  exact Real.rpow_lt_one_of_one_lt_of_neg p.large
    (by linarith [p.moment,show 0 < η by norm_num [η]])

theorem A₁_zero : o.step.factor o.gap o.v = 0 := by
  obtain ⟨K,c,hK,hc,hb,H⟩ := o.calibration
  obtain ⟨a,b,B,h,hi⟩ := o.ibp
  have hl := zero_lt_one.trans p.large
  apply o.step.eliminate (B := B) o.gap o.probe hK hc hb H.lower o.v
    (by positivity : 0 ≤ (L^(3-Δ))⁻¹) o.separation
  intro n
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,
    ← abs_of_pos (by positivity : 0 < (L^(3-Δ))^n),← abs_mul,
    show (L^(3-Δ))^n * o.probe n (it o.T n o.v) = b n - a n by linarith [hi n]]
  exact (abs_sub _ _).trans (by linarith [h n])

theorem trajectory (n : ℕ) : o.orbit n ≤ (o.h+o.d)^n * ‖o.v.2‖ := by
  have H := o.step.decompose o.gap o.v n
  rw [o.A₁_zero p,zero_smul,sub_zero] at H
  exact H

theorem response {Z : ℕ → ℕ → R3 → ℝ} (h : Runs L Δ true o.orbit Z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n m x, |Z n m x| ≤ D * (o.h+o.d)^n := by
  obtain ⟨K,A,H,hA,hr⟩ := h
  let r := rate L Δ
  let C := PairRun.fee K (shell L Δ) r
  have hn := add_nonneg o.gap.hn o.gap.dn
  have hl := zero_lt_one.trans p.large
  have hd : o.h+o.d ≤ 1 := by
    have hp : 0 ≤ Δ := by linarith [p.dim,p.small]
    exact (le_mul_of_one_le_left hn (Real.one_le_rpow p.large.le hp)).trans (o.decay p).le
  have hk := H.kn
  have hc : 0 ≤ C := (mul_nonneg hk (mul_nonneg (zero_le_one.trans H.sz) hk)).trans
    (PairRun.fee_lower H).2
  have hrg : 0 < 1-r := sub_pos.mpr H.lt
  refine ⟨K * (C+C) * (A*‖o.v.2‖) * (1-r)⁻¹,by positivity,fun n m x => ?_⟩
  let f := fun _ : ℕ => A * ‖o.v.2‖ * (o.h+o.d)^n
  have hv (i : ℕ) : A*o.orbit (n+i) ≤ f i := by
    unfold f
    rw [mul_assoc,mul_comm ‖o.v.2‖]
    refine mul_le_mul_of_nonneg_left ((o.trajectory p _).trans ?_) hA
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hn hd)) (norm_nonneg _)
  obtain ⟨c,b,e,hs,h₀,⟨P⟩⟩ := hr n m x
  have fn (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have Hs := hasSum_geometric_of_lt_one H.rp.le H.lt
  have Hm := (Hs.summable.sum_le_tsum (Finset.range (m+1))
    (fun i _ => pow_nonneg H.rp.le i)).trans_eq Hs.tsum_eq
  have H₁ : (∑ i ∈ Finset.range (m+1), f i * reach L ‖x‖ i * responseRate true r ^ i)
      ≤ f 0 * (1-r)⁻¹ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Hm (fn 0))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (fn i) ?_) (pow_nonneg H.rp.le i)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  refine ((P.run.enlarge H hs hv).response_bound H hs h₀ fn).trans ((mul_le_mul_of_nonneg_left H₁
    (show 0 ≤ K*(C+C) by positivity)).trans_eq ?_)
  unfold f
  ring

theorem endpoints {σ : R3 → ℝ} {f : Test} {W : ℕ → ℕ → ℝ} {T : ℕ → ℕ → R3 → ℝ}
    (z : Ends L Δ σ f W T o.orbit) (hf' : HasCompactSupport f) (hs' : Continuous σ) :
    SmallEnd z.cut.uv ∧ SmallEnd (Function.swap z.cut.ir) ∧
      ∃ C, ∀ n, |z.cut.ir n 1| ≤ C := by
  obtain ⟨A,B,hA,hB,hs,hf⟩ := local_bound hf' hs'
  obtain ⟨D,hD,hv⟩ := o.response p z.odd
  obtain ⟨K,hK,hI⟩ := z.ir
  have hl := zero_lt_one.trans p.large
  exact ⟨z.cut.small p.large (by linarith [p.dim,p.positive]) z.integrable z.range
    hA hB hD hs hf (add_nonneg o.gap.hn o.gap.dn) (o.decay p) hv,
    hI.small hK hl p.ir,_,hI.bound hK hl 1⟩
end OddInput

namespace WardInput
variable (u : WardInput X Y V L Δ ε) (p : Range L Δ ε)

lemma dil_id (f : Test) (hf : HasCompactSupport f) (n m : ℕ) :
    u.dilW f n m = u.J n m f + (u.dilation f hf).cut.uv n m + (u.dilation f hf).cut.ir n m := by
  simpa only [one_mul,u.integral _ hf] using (u.dilation f hf).cut.identity n m

include p

theorem J_bounded : ∃ B, ∀ n, |u.J n 1 u.mass.f₀| ≤ B := by
  obtain ⟨hU,_,C,hC⟩ := u.odd.endpoints p (u.dilation _ u.mass.support)
    u.mass.support continuous_const
  obtain ⟨B,hB⟩ := u.bounded
  obtain ⟨k,hk⟩ := hU 1 one_pos
  let U := fun n => (u.dilation _ u.mass.support).cut.uv n 1
  let D := ∑ i ∈ Finset.range k, |U i|
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B+1+D+C,fun n => ?_⟩
  have hu : |U n| ≤ 1+D := by
    by_cases hn : k ≤ n
    · exact (hk n hn 1).trans (le_add_of_nonneg_right hd)
    · exact le_trans (Finset.single_le_sum (f := fun i => |U i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr (not_le.mp hn))) (le_add_of_nonneg_left zero_le_one)
  have h := hB n
  rw [u.dil_id _ u.mass.support] at h
  unfold U at hu
  rw [abs_le] at h hu
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (hC n)).1,(abs_le.mp (hC n)).2]

theorem tangent :
    ∀ n, ‖it u.bulk.T n u.bulk.init‖ ≤ (1-ε)^n * ‖u.bulk.init‖ := by
  obtain ⟨B,hB⟩ := u.J_bounded p
  obtain ⟨c,C,hc,hC,H,H'⟩ := u.mass.calibration
  refine u.bulk.stable u.mass.support u.mass.dn u.mass.tn u.mass.zero u.mass.drift
    u.mass.separation hc hC (fun n x => ?_) hB
  have h := H.lower n
  rw [abs_neg] at h
  have hi := H' n x
  rw [map_sub,map_smul,smul_eq_mul,abs_sub_comm] at hi
  have ht := abs_sub_abs_le_abs_sub
    (x.1 * u.bulk.test u.mass.support 1 n (e V)) (u.bulk.test u.mass.support 1 n x)
  rw [abs_mul] at ht
  linarith only [ht,hi,mul_le_mul_of_nonneg_left h (abs_nonneg x.1)]

theorem J_decay (f : Test) (hf : HasCompactSupport f) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |u.J n m f| ≤ B * (1-ε)^n :=
  u.bulk.integrated hf (u.tangent p) m

theorem centered_decay :
    u.even.step.A₂ u.even.gap₂ u.even.gap₄ u.even.v = 0 ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n, u.even.orbit n ≤ B * ((1-ε)/L^3)^n := by
  obtain ⟨B,hB,H⟩ := u.J_decay p _ u.even.support 1
  obtain ⟨K,c,hK,hc,hF,h₂,h₄⟩ := u.even.calibration
  have hl := zero_lt_one.trans p.large
  have he := sub_pos.mpr p.small
  have H' (i : ℕ) : |u.even.probe i (it u.even.T i u.even.v)| ≤
      B * ((1-ε)/L^3) * ((1-ε)/L^3)^i := by
    have h := H (i+1)
    rw [u.even.center,abs_mul,abs_of_pos (by positivity : 0 < (L^3)^(i+1))] at h
    rw [mul_assoc,← pow_succ',div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact h
  obtain ⟨h₂',hb⟩ := u.even.step.point u.even.gap₂ u.even.gap₄ u.even.v u.even.probe
    hK hc hF h₂.lower h₄.lower (u.even.rem.trans u.even.faster) u.even.separation H'
  exact ⟨h₂',_,by positivity,hb⟩

theorem envelope_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, u.even.envelope N ≤ C * ((1-ε)/L^3)^N := by
  obtain ⟨B,hB,H⟩ := (u.centered_decay p).2
  have hl := zero_lt_one.trans p.large
  have he := sub_pos.mpr p.small
  have hq : 0 < (1-ε)/L^3 := by positivity
  refine ⟨1+B/((1-ε)/L^3),by positivity,fun N => ?_⟩
  cases N with
  | zero => rw [EvenInput.envelope,pow_zero,mul_one]; exact le_add_of_nonneg_right (by positivity)
  | succ n =>
    rw [EvenInput.envelope,add_mul,pow_succ' ((1-ε)/L^3) n,← mul_assoc (B / _),
      div_mul_cancel₀ _ hq.ne']
    exact (H n).trans (le_add_of_nonneg_left (by positivity))

theorem spatial (f : Test) (hf : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n m x, |u.point f n m x| ≤
      C * (1-ε)^n * (1+‖x‖)^(-(3+2*Δ-3*η)) := by
  obtain ⟨B,hB,H⟩ := u.envelope_decay p
  obtain ⟨K,A,hk,hA,h⟩ := u.centered f hf
  have hl := zero_lt_one.trans p.large
  obtain ⟨C,hC,hc⟩ := point_decay (F := fun n m x => u.point f n m x / (L^3)^n)
    p.large p.positive.le p.small.le (by linarith [p.moment]) (mul_nonneg hA hB) hk
    (fun n m x => by
      obtain ⟨c,b,e,hS,h0,⟨P⟩⟩ := h n m x
      exact ⟨c,b,e,hS,h0,⟨P.run.enlarge hk hS (fun i => by
        rw [mul_assoc A B]; exact mul_le_mul_of_nonneg_left (H _) hA)⟩⟩)
  refine ⟨C,hC,fun n m x => ?_⟩
  simpa only [mul_div_cancel₀ _ (by positivity : (L^3)^n ≠ 0)] using hc n m x
end WardInput
end ConformalPhi4.Abstract
