import ConformalQFT.WightmanEdge

/-! If a vector is orthogonal to the boundary products, pairing with
the point vectors vanishes on each real translate of the height ray.
Only compactly supported real tests are needed. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1300000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {w : ℂ}

def realSites (x : Sites n) := realPt ∘ x

@[fun_prop] lemma realSites_cont : Continuous (realSites (n := n)) := by
  unfold realSites realPt
  fun_prop

lemma plane_eq (w : ℂ) (x : Sites n) :
    plane w x = realSites x + w • realSites (clock n) := rfl

def liftTest (V : Word → H) (f : Tests n) (w : ℂ) := ∫ x, tensor f x • raised V w x

lemma tensor_place (x y : Sites n) (f : Tests n) :
    tensor (placeAll x f) y = tensor f (y-x) := by
  simp only [tensor_apply,placeAll,place_apply,Pi.sub_apply]

lemma lift_translate (V : Word → H) (f : Tests n) (s t : ℝ) :
    liftTest V f (s+height t) = rayIntegral (raised V) (tensor (placeAll (s • clock n) f)) t := by
  unfold rayIntegral liftTest
  rw [← integral_add_right_eq_self
    (fun x => tensor (placeAll (s • clock n) f) x • raised V (height t) x) (s • clock n)]
  simp only [tensor_place,add_sub_cancel_right,add_comm (s:ℂ),raised,plane_shift]

lemma lift_place (V : Word → H) (f : Tests n) (x : Sites n) (w : ℂ) :
    liftTest V (placeAll x f) w = ∫ a, testProduct f a • raised V w (a+x) := by
  unfold liftTest
  rw [← integral_add_right_eq_self _ x]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [tensor_place,add_sub_cancel_right,← Complex.coe_smul (testProduct f a)]
  rfl

lemma compact_placed {r : ℝ} {f : Tests n} (hr : 0 ≤ r) (hf : Localized r f) (x : Sites n) :
    HasCompactSupport (testProduct (placeAll x f)) := by
  have h : testProduct (placeAll x f) = testProduct f ∘ Homeomorph.subRight x := by
    funext a; simp [testProduct,placeAll,place_apply]
  rw [h]
  exact (prod_compact hr hf).comp_homeomorph _

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma lift_analytic {f : Tests n} (hf : HasCompactSupport (testProduct f)) :
    AnalyticOnNhd ℂ (liftTest V f) half := by
  have h (w : ℂ) : liftTest V f w =
      ∫ x, testProduct f x • packet V (realSites x+w • realSites (clock n)) := by
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [← Complex.coe_smul (testProduct f a)]
    rfl
  rw [funext h]
  intro u hu
  have ha := analytic_integral (μ := volume) (buffer_open n 0) (packet_analytic hi hc he hv hd n)
    realSites_cont (prod_continuous _) hf (z := u • realSites (clock n))
    (fun a _ => plane_mem a hu)
  exact ha.comp (f := fun w : ℂ => w • realSites (clock n)) (analyticAt_id.smul analyticAt_const)

lemma boundary_slope (f : Kernel n) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖rayIntegral (raised V) f t - boundary V f‖ ≤ C*t := by
  refine slope_bound (boundary_limit hi hc hv he hd f)
    (boundary_limit hi hc hv he hd (boundaryDeriv (clock n) f)) fun t ht =>
      ray_differential (fun x w hw => ?_) (fun _ hw => raised_cont hi hc hv he hd _ hw)
        (fun w _ s x => ?_) (fun _ hw x => raised_box hi hc hv he hd hw x) f ht
  · exact ((packet_analytic hi hc he hv hd _ _ (plane_mem x hw)).comp (f := fun u => plane u x)
      (plane_analytic x w)).differentiableAt
  simp only [raised,plane_shift]

variable {v : H} (ho : ∀ u, ⟪v,products V u⟫_ℂ = 0)
include ho

lemma lift_orthogonal {f : Tests n} (hf : HasCompactSupport (testProduct f)) (hw : w ∈ half) :
    ⟪v,liftTest V f w⟫_ℂ = 0 := by
  let F (s) := ⟪v,liftTest V f s⟫_ℂ
  have hF : AnalyticOnNhd ℂ F half := fun _ h =>
    ((innerSL ℂ v).analyticAt _).comp (lift_analytic hi hc hv he hd hf _ h)
  refine edge_zero hF (fun s => ?_) hw
  let g := placeAll (s • clock n) f
  obtain ⟨C,hC,h⟩ := boundary_slope hi hc hv he hd (tensor g)
  have hz := ho (List.ofFn g)
  rw [products_ofFn] at hz
  refine ⟨(‖v‖+1)*C,by positivity,?_⟩
  filter_upwards [h,Jet.near] with t ht ht'
  have hp := ht'.1
  change ‖⟪v,liftTest V f _⟫_ℂ‖ ≤ _
  rw [lift_translate,← sub_zero ⟪v,_⟫_ℂ,← hz,← inner_sub_right,mul_assoc]
  exact (norm_inner_le_norm ..).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    ht (norm_nonneg _) (by positivity))

lemma raised_orthogonal (hw : w ∈ half) (x : Sites n) : ⟪v,raised V w x⟫_ℂ = 0 := by
  have hc' := raised_cont hi hc hv he hd n hw
  have h : ContinuousAt (fun a => raised V w (a+x)) 0 :=
    (hc'.comp (continuous_add_const x)).continuousAt
  have hlim := normalized_limit (w := fun k => testProduct (delta n k)) (μ := volume)
    (step_tendsto.mono_right nhdsWithin_le_nhds) (fun _ => prod_int _)
    (delta_mass n) (delta_pos n) (delta_near n) h (Eventually.of_forall fun k =>
      ((prod_continuous (delta n k)).smul (hc'.comp (continuous_add_const x))).aestronglyMeasurable)
  rw [zero_add] at hlim
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hlim) ?_
  refine tendsto_const_nhds.congr fun k => ?_
  have heq := lift_orthogonal hi hc hv he hd ho
    (compact_placed (step_pos k).le (delta_local n k) x) hw
  rwa [lift_place,eq_comm] at heq

end
end ConformalQFT.Spacetime.Wick
