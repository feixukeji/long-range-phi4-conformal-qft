import ConformalPhi4.WardBlockComplexIntegrated

/-! Holomorphy on the closed unit disk under the periodic shell integral. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) discAnalyticEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (k : ℕ)

omit [NeZero a] [NeZero P.L] in
lemma differentiable_integral_unit {μ : Measure Sm} {G : Sm → ℂ → ℂ}
    (hg : ∀ ζ, Differentiable ℂ (G ζ))
    (hm : ∀ z, ‖z‖ ≤ 2 → Measurable fun ζ => G ζ z)
    {M : Sm → ℝ} (hi : Integrable M μ)
    (hM : ∀ᵐ ζ ∂μ, ∀ z, ‖z‖ ≤ 2 → ‖G ζ z‖ ≤ M ζ) :
    ∀ z ∈ Metric.closedBall (0:ℂ) 1, DifferentiableAt ℂ (fun z => ∫ ζ, G ζ z ∂μ) z := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
  let F (ζ : Sm) (w : ℂ) := G ζ (z+w/2)
  have hF (ζ) : Differentiable ℂ (F ζ) :=
    (hg ζ).comp (show Differentiable ℂ (fun w : ℂ => z+w/2) by fun_prop)
  have hh (w : ℂ) (hw : ‖w‖ ≤ 2) : ‖z+w/2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,Complex.norm_ofNat]; linarith
  have hm' (w : ℂ) (hw : ‖w‖ ≤ 2) : Measurable fun ζ => F ζ w := hm _ (hh w hw)
  have hM' : ∀ᵐ ζ ∂μ, ∀ w : ℂ, ‖w‖ ≤ 2 → ‖F ζ w‖ ≤ M ζ :=
    hM.mono fun ζ H w hw => H _ (hh w hw)
  have h₁ := (circle_integral hF hm' hi hM').1
  let U := Metric.ball (0:ℂ) 1
  have hs : U ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ one_pos
  have he : ∀ᶠ w in 𝓝 (0:ℂ), AEStronglyMeasurable (fun ζ => F ζ w) μ := by
    filter_upwards [hs] with w hw
    have hw' : ‖w‖ < 1 := by simpa [U] using hw
    exact (hm' w (hw'.le.trans one_le_two)).aestronglyMeasurable
  have h₀ : Integrable (fun ζ => F ζ 0) μ :=
    hi.mono' (hm' 0 (by simp)).aestronglyMeasurable (hM'.mono fun _ h => h 0 (by simp))
  have hb : ∀ᵐ ζ ∂μ, ∀ w ∈ U, ‖deriv (F ζ) w‖ ≤ M ζ := by
    filter_upwards [hM'] with ζ hζ
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa [U] using hw
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w)
      one_pos (hF ζ).diffContOnCl (C := M ζ) ?_).trans_eq (div_one _)
    intro t ht
    have ht' : ‖t-w‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using ht
    exact hζ t (by linarith [norm_sub_norm_le t w])
  have hd : DifferentiableAt ℂ (fun w => ∫ ζ, F ζ w ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w ζ => F ζ w) (F' := fun w ζ => deriv (F ζ) w) hs he h₀
      h₁.aestronglyMeasurable hb hi (ae_of_all _ fun ζ w _ => (hF ζ w).hasDerivAt)).2.differentiableAt
  have he' : (fun w => ∫ ζ, G ζ w ∂μ) =
      (fun w => ∫ ζ, F ζ w ∂μ) ∘ (fun t => 2*(t-z)) := by
    ext w : 1
    simp only [Function.comp_apply,F,show z + 2*(w-z)/2 = w by ring]
  rw [he']
  exact DifferentiableAt.comp z (by simpa using hd) (by fun_prop)

open Reblock

include hc hx ha hφ room in
lemma product_holomorphic (S : Finset (Finset (Site (a*P.L)))) (I : Finset (Site (a*P.L)))
    (hd : PW (Apart Adj) id S) (hne : ∀ Y ∈ S, Y.Nonempty)
    (hw : z ∈ Metric.closedBall (0:ℂ) 1) :
    DifferentiableAt ℂ (fun w => ∫ ζ, diskProduct A g m k x φ S I ζ w ∂lawAt A a) z := by
  have h := periodic_large (by omega : 3 ≤ a) (lawAt_spec A a) room.toRoom.strong univ φ
  let b := patchCost A ^ S.card * 4^I.card
  let G := diskProduct A g m k x φ S I
  have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
  have hM : ∀ᵐ ζ ∂lawAt A a, ∀ z : ℂ, ‖z‖ ≤ 2 →
      ‖G ζ z‖ ≤ b * liftedG A (univ : Finset (Site a)) φ ζ := by
    filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hζ
    rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hζ
    intro z hz
    rw [liftedG_eq A _ hφ hζ,show children P.L (univ : Finset (Site a)) = univ by
      ext; simp [mem_child_chart]]
    exact diskProduct_bound hc hx hz ha' room.toRoom S I k φ ζ (down_add_periodic hφ hζ ε) hd hne
  exact differentiable_integral_unit (G := G) (fun ζ => diskProduct_entire S I A g m k x φ ζ)
    (fun z hz => diskProduct_meas hc hx hz ha' room.toRoom S I k φ) (h.1.const_mul b) hM z hw

local notation "dsAt" => fun t => discSlice a A g m k x t φ
local notation "inputAt" => fun t => inNoise (L := P.L) ε φ (diskPatch A g m k x t (a*P.L))

include hc hx ha hφ room in
lemma fluctuation_holomorphic (Y : Finset (Site a)) (hw : z ∈ Metric.closedBall (0:ℂ) 1) :
    DifferentiableAt ℂ (fun t => ((dsAt) t).integrated (lawAt A a) ((inputAt) t) Y) z := by
  unfold Slice.integrated 𝒮 Extraction.act
  refine DifferentiableAt.fun_sum fun S hS => ?_
  have hsub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
  unfold wgt
  by_cases hv : Ok Adj S
  swap
  · simp only [if_neg hv]; exact differentiableAt_const _
  simp only [if_pos hv,Pi.mul_apply,Finset.prod_apply]
  refine (product_holomorphic hc hx ha hφ room k S.toLeft S.toRight hv.1 ?_ hw).mul ?_
  · intro X hX
    exact (mem_polys.mp (inl_mem_disjSum.mp (hsub (mem_toLeft.mp hX)))).2
  exact (Differentiable.fun_finsetProd fun i _ => diskBase_entire A g m k x (down P.L ε φ) i) z

end
end ConformalPhi4.Volume
