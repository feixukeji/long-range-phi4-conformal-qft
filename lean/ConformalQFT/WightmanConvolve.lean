import ConformalQFT.WightmanPointIntegral

/-! Integration against a compactly supported weight commutes with
analytic continuation in a common translation parameter. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1200000

section Parameter
variable {X E H : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {w : X → ℝ}

private def extWeight (w : X → ℝ) (f : C(↥(tsupport w),H)) (x : X) : H := by
  classical
  exact if h : x ∈ tsupport w then w x • f ⟨x,h⟩ else 0

omit [CompleteSpace H] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma extWeight_bound [CompactSpace (↥(tsupport w))] (f : C(↥(tsupport w),H)) (x : X) :
    ‖extWeight w f x‖ ≤ ‖w x‖ * ‖f‖ := by
  unfold extWeight
  split
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  rw [norm_zero]; positivity

omit [CompleteSpace H] in
private lemma extWeight_int (hw : Continuous w) (hs : HasCompactSupport w)
    [CompactSpace (↥(tsupport w))] (f : C(↥(tsupport w),H)) :
    Integrable (extWeight w f) μ := by
  have hk : IsCompact (tsupport w) := hs
  have hm : ContinuousOn (extWeight w f) (tsupport w) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((hw.comp continuous_subtype_val).smul f.continuous).congr fun a => by
      simp [domRestrict,extWeight,a.property]
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport w) ?_).mp
    (hm.integrableOn_compact hk)
  intro x hx
  exact by_contra fun h => hx (by simp [extWeight,h])

private def integrateWeight (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (hw : Continuous w) (hs : HasCompactSupport w) [CompactSpace (↥(tsupport w))] :
    C(↥(tsupport w),H) →L[ℂ] H := by
  let L : C(↥(tsupport w),H) →ₗ[ℂ] H := {
    toFun f := ∫ x, extWeight w f x ∂μ
    map_add' f g := by
      rw [← integral_add (extWeight_int hw hs _) (extWeight_int hw hs _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [extWeight]; split <;> simp [smul_add]
    map_smul' c f := by
      rw [RingHom.id_apply,← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [extWeight]; split <;> simp [smul_comm c] }
  refine L.mkContinuous (∫ x, ‖w x‖ ∂μ) fun f => ?_
  exact (norm_integral_le_of_norm_le
    ((hw.integrable_of_hasCompactSupport hs).norm.mul_const ‖f‖)
    (ae_of_all μ fun x => extWeight_bound f x)).trans_eq (integral_mul_const ..)

lemma analytic_integral {F : E → H} {U : Set E} {z : E} {p : X → E}
    (ho : IsOpen U) (hf : AnalyticOnNhd ℂ F U) (hp : Continuous p)
    (hw : Continuous w) (hs : HasCompactSupport w) (hz : ∀ a ∈ tsupport w, p a + z ∈ U) :
    AnalyticAt ℂ (fun y => ∫ a, w a • F (p a+y) ∂μ) z := by
  let K := ↥(tsupport w)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hs
  have h : AlongLines F U := by
    refine ⟨hf.continuousOn, fun x hx v => ?_⟩
    have h₁ : AnalyticAt ℂ F (x+(0:ℂ) • v) := by simpa using hf x hx
    exact h₁.differentiableAt.comp (f := fun t : ℂ => x+t • v) _ (by fun_prop)
  let b := Module.finBasis ℂ E
  let c (i) := (b.coord i).toContinuousLinearMap
  obtain ⟨G,hG,hg⟩ := Cauchy.family_series ho h c b Finset.univ K
    (fun a => p a.val+z) ((hp.comp continuous_subtype_val).add continuous_const)
    (fun a => hz _ a.property)
  let L := integrateWeight (H := H) μ hw hs
  have h₁ : AnalyticAt ℂ (fun y => L (G (y-z))) z :=
    (L.analyticAt _).comp ((show AnalyticAt ℂ G (z-z) by rwa [sub_self]).comp
      (f := fun y => y-z) (analyticAt_id.sub analyticAt_const))
  refine h₁.congr ?_
  have ht : Tendsto (fun y => y-z) (𝓝 z) (𝓝 0) := by
    simpa using (continuous_id.tendsto z).sub_const z
  filter_upwards [ht.eventually hg] with y hy
  change (∫ a, extWeight w (G (y-z)) a ∂μ) = _
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only [extWeight]
  split
  next ha =>
    rw [hy,show (∑ i, c i (y-z) • b i) = y-z from b.sum_repr _,add_assoc,add_sub_cancel]
  next ha => simp [image_eq_zero_of_notMem_tsupport ha]

end Parameter

variable {n : ℕ} {r s : ℝ} {x : Sites n} {z : Points n}

def rotate (x : Sites n) := wick ∘ x

@[fun_prop] lemma rotate_continuous : Continuous (rotate (n := n)) :=
  continuous_pi fun i => continuous_wick.comp (continuous_apply i)

lemma rotate_add (x y : Sites n) : rotate (x+y) = rotate x + rotate y :=
  funext fun _ => wick_add ..

lemma rotated_buffer (hz : z ∈ buffer n (r+s)) {a : Sites n} (ha : ∀ i, ‖a i‖ ≤ r) :
    rotate a + z ∈ buffer n s := by
  have h (i) : |a i 0| ≤ r := (PiLp.norm_apply_le (a i) 0).trans (ha i)
  constructor
  · intro i
    have ht : wick (a i + r • e₀) ∈ closedUpper := wick_mem_closed (by
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,e₀_time,mul_one]
      linarith [(abs_le.mp (h i)).1])
    have he := upper_add (hz.1 i) ht
    rw [timeStep_add,wick_add] at he
    change wick (a i)+z i-timeStep s ∈ upper
    convert he using 1
    unfold timeStep
    abel
  intro i j hij
  have ht : wick (a j-a i+(2*r) • e₀) ∈ closedUpper := wick_mem_closed (by
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,e₀_time,mul_one]
    linarith [(abs_le.mp (h j)).1,(abs_le.mp (h i)).2])
  have he := upper_add (hz.2 i j hij) ht
  rw [mul_add,timeStep_add,wick_add,wick_sub] at he
  change (wick (a j)+z j)-(wick (a i)+z i)-timeStep (2*s) ∈ upper
  convert he using 1
  unfold timeStep
  abel

end
end ConformalQFT.Spacetime.Wick
