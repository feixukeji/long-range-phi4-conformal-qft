import ConformalPhi4.WardBlockDiskProduct

/-! Differentiation of the fluctuation activity on arbitrary periodic
supports, including supports without an ordinary lift. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) fluctDerivativeEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

open Reblock
variable (room : Room A) (k : ℕ)
local notation "pathAt" => layerPath A g m k x
local notation "sliceAt" => fun t : ℝ => stateSlice a A (layerPath A g m k x t) φ
local notation "fineAt" => fun t : ℝ => inNoise (L := P.L) ε φ
    (patchedK A g m k (layerPath A g m k x t) (a*P.L))

include hc hx ha hφ room in
theorem product_diff (S : Finset (Finset (Site (a*P.L)))) (I : Finset (Site (a*P.L)))
    (hd : PW (Apart Adj) id S) (hne : ∀ Y ∈ S, Y.Nonempty) :
    DifferentiableAt ℝ (fun t => ∫ ζ, ((∏ Y ∈ S, (fineAt) t Y) *
      ∏ j ∈ I, ((sliceAt) t).p j) ζ ∂lawAt A a) 0 := by
  have h := periodic_large (by omega : 3 ≤ a) (lawAt_spec A a) room.strong univ φ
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
    exact diskProduct_bound hc hx hz ha' room S I k φ ζ (down_add_periodic hφ hζ ε) hd hne
  have ht := circle_integral (G := G) (fun ζ => diskProduct_entire S I A g m k x φ ζ)
    (fun z hz => diskProduct_meas hc hx hz ha' room S I k φ) (h.1.const_mul b) hM
  refine ht.2.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  refine integral_congr_ae ?_
  filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hζ
  rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hζ
  simp only [G,diskProduct,diskPatch_real,diskP_real hφ _ _ _ _ _ _ hζ,Pi.mul_apply,
    Finset.prod_apply,inNoise]

include hφ in
lemma base_diff (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (i : Site (a*P.L)) :
    Differentiable ℝ (fun t => (stateSlice a A (layerPath A g m k x t) φ).v i) := by
  simp_rw [← diskBase_real hφ A g m k x i]
  exact ((diskBase_entire A g m k x (down P.L ε φ) i).restrictScalars ℝ).comp
    Complex.ofRealCLM.differentiable

include hc hx ha hφ room in
theorem fluctuation_diff (Y : Finset (Site a)) :
    DifferentiableAt ℝ (fun t => ((sliceAt) t).integrated (lawAt A a) ((fineAt) t) Y) 0 := by
  unfold Slice.integrated 𝒮 Extraction.act
  refine DifferentiableAt.fun_sum fun S hS => ?_
  have hsub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
  unfold wgt
  by_cases hv : Ok Adj S
  swap
  · simp only [if_neg hv]; exact differentiableAt_const _
  simp only [if_pos hv]
  refine (product_diff hc hx ha hφ room k S.toLeft S.toRight hv.1 ?_).mul ?_
  · intro X hX
    exact (mem_polys.mp (inl_mem_disjSum.mp (hsub (mem_toLeft.mp hX)))).2
  exact (Differentiable.fun_finsetProd fun i _ => base_diff hφ A g m k x i) 0

end
end ConformalPhi4.Volume
