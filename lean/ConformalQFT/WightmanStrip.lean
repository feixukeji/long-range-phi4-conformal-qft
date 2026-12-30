import ConformalQFT.WightmanGrid
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Holomorphic continuation of local symmetric orbits. This construction
does not require closedness of any infinitesimal generator. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {r : ℝ} {u : ℝ → H}

omit [CompleteSpace H] in
private lemma grid_tendsto (h : SymmetricCurve u 1) (F : ℕ → ℂ → H)
    (hd : ∀ n, Differentiable ℂ (F n))
    {C : ℝ} (hb : ∀ n, ∀ z ∈ band 1, ‖F n z‖ ≤ C)
    (he : ∀ n k : ℕ, 0 < k → k ≤ 2*(n+1) →
      F n ((k:ℝ)/(n+1:ℕ)-1 : ℝ) = u ((k:ℝ)/(n+1:ℕ)-1))
    {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : Tendsto (fun n => F n x) atTop (𝓝 (u x)) := by
  have ha : 0 < x+1 := by linarith [hx.1]
  let k (n : ℕ) := ⌊(x+1)*((n+1:ℕ):ℝ)⌋₊
  let t (n : ℕ) := (k n:ℝ)/(n+1:ℕ)-1
  have ht : Tendsto t atTop (𝓝 x) := by
    have ht' := ((tendsto_nat_floor_mul_div_atTop ha.le).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).sub_const 1
    rw [add_sub_cancel_right] at ht'
    exact ht'
  have htx : Tendsto (fun n => (t n : ℂ)) atTop (𝓝 (x:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hx' : (x : ℂ) ∈ band 1 := hx
  obtain ⟨δ,hδ,hδ'⟩ := Metric.isOpen_iff.mp (band_open 1) _ hx'
  have hc : ContinuousAt u x := h.1.continuousAt
    (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have ht' : Tendsto (fun n => F n (t n)) atTop (𝓝 (u x)) := by
    refine (hc.tendsto.comp ht).congr' ?_
    have hk := (tendsto_nat_floor_mul_atTop _ ha).comp (tendsto_add_atTop_nat 1)
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
    refine (he n (k n) hn ?_).symm
    exact Nat.floor_le_of_le (by push_cast; nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto (fun n => (C+C)/δ * dist (t n : ℂ) x) atTop (𝓝 0) := by
    simpa using (htx.dist (tendsto_const_nhds (x := (x:ℂ)))).const_mul ((C+C)/δ)
  refine ht'.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ hlim)
  filter_upwards [htx.eventually (Metric.ball_mem_nhds _ hδ)] with n hn
  exact local_bound (hd n).differentiableOn (hb n) hδ hδ' hn

private lemma unit_strip (h : SymmetricCurve u 1) :
    ∃ f : ℂ → H, AnalyticOnNhd ℂ f (band 1) ∧ ∀ x ∈ Ioo (-1:ℝ) 1, f x = u x := by
  choose F hd hb he using fun n : ℕ => grid h (Nat.succ_pos n)
  have ht := @grid_tendsto H _ _ u h F hd _ hb he
  have hh : ∀ᶠ x : ℝ in 𝓝[>] 0, CauchySeq (fun n => F n (0+x)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [zero_add]
    exact (ht ⟨by linarith [hx.1],hx.2⟩).cauchySeq
  obtain ⟨f,hf,hf'⟩ := vitali (band_open 1) (band_connected 1) (band_zero one_pos)
    (fun n => (hd n).differentiableOn) hb hh
  exact ⟨f,hf,fun x hx => tendsto_nhds_unique (hf' x hx) (ht hx)⟩

lemma strip_extension (hr : 0 < r) (h : SymmetricCurve u r) :
    ∃ f : ℂ → H, AnalyticOnNhd ℂ f (band r) ∧ ∀ x ∈ Ioo (-r) r, f x = u x := by
  let v (t : ℝ) := u (t*r)
  have hs (x : ℝ) (hx : x ∈ Icc (-2*1:ℝ) (2*1)) : x*r ∈ Icc (-2*r) (2*r) := by
    simpa only [mul_one,mem_Icc] using And.intro (mul_le_mul_of_nonneg_right hx.1 hr.le)
      (mul_le_mul_of_nonneg_right hx.2 hr.le)
  have hv : SymmetricCurve v 1 := by
    refine ⟨h.1.comp (continuous_id.mul continuous_const).continuousOn hs,?_⟩
    intro a ha b hb c hc d hd he
    exact h.2 _ (hs a ha) _ (hs b hb) _ (hs c hc) _ (hs d hd)
      (by rw [← add_mul,← add_mul,he])
  obtain ⟨f,hf,he⟩ := unit_strip hv
  have hm (z : ℂ) (hz : z ∈ band r) : z/(r:ℂ) ∈ band 1 := by
    rw [band,mem_ofPred,Complex.div_ofReal_re,lt_div_iff₀ hr,div_lt_iff₀ hr]
    constructor <;> linarith [hz.1,hz.2]
  refine ⟨fun z => f (z/r),fun z hz => (hf _ (hm z hz)).comp
    (f := fun x => x / (r:ℂ)) (analyticAt_id.div_const), fun x hx => ?_⟩
  have hx' : x/r ∈ Ioo (-1:ℝ) 1 := by
    rw [mem_Ioo,lt_div_iff₀ hr,div_lt_iff₀ hr]
    constructor <;> linarith [hx.1,hx.2]
  dsimp only
  rw [← Complex.ofReal_div,he _ hx']
  exact congrArg u (div_mul_cancel₀ _ hr.ne')

end
end ConformalQFT.Spacetime.Wick
