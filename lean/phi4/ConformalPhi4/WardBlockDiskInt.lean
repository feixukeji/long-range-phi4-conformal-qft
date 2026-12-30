import ConformalPhi4.WardBlockDiskGas

/-! A fixed-volume derivative under one shell integral. The domination
uses a circle of radius one about every point in the open unit disk. -/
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
local instance (priority := high) diskIntegralEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (room : Room A)

include hc hx hz ha room in
lemma disk_meas (k : ℕ) (ψ : Sm) :
    Measurable (fun ζ => diskGas a A g m k x (ψ+ζ) z) := by
  have hu (Y : Finset Blk) : OnBlocks Y (fun ζ : Sm => ψ+ζ) :=
    fun _ _ y _ => measurable_const.add (ev_meas_at y)
  have h₁ (i : Site a) : Measurable (fun ζ => torusCells A g m k x (ψ+ζ) a z i) := by
    let y := sectionCell i
    have h := A.trace_bound (X := {y}) (i := 0) (by simp [y,sectionCell,block])
    exact ((hu {y}).read (mem_singleton_self _)).apply
      (h.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have h₂ (Y : Finset (Site a)) :
      Measurable (fun ζ => diskPatch A g m k x z a Y (ψ+ζ)) :=
    (disk_full hc hx hz ha room k).1.eval
      (fun t _ => measurable_const.add (ev_meas_at t.ofLp))
  exact Finset.measurable_sum _ fun S _ => Measurable.mul
    (Finset.measurable_prod _ fun i _ => h₁ i) (Finset.measurable_prod _ fun Y _ => h₂ Y)

include ha hc hx room in
lemma disk_majorant (k : ℕ) (hφ : φ ∈ periodicSet a) :
    ∃ M : Sm → ℝ, Integrable M (lawAt A a) ∧ ∀ᵐ ζ ∂lawAt A a, ∀ z : ℂ, ‖z‖ ≤ 2 →
      ‖diskGas (a*P.L) A g m k x (down P.L ε φ + ζ) z‖ ≤ M ζ := by
  let X : Finset (Site a) := univ
  have h := periodic_large (by omega : 3 ≤ a) (lawAt_spec A a) room.strong X φ
  refine ⟨fun ζ => gasBound (a*P.L) A * liftedG A X φ ζ,h.1.const_mul _,?_⟩
  filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hζ
  rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hζ
  intro z hz
  rw [liftedG_eq A X hφ hζ,show children P.L X = univ by ext; simp [X,mem_child_chart]]
  exact disk_gas_bound hc hx hz (ha.trans (Nat.le_mul_of_pos_right a P.odd.pos))
    (down_add_periodic hφ hζ ε) room k

omit [NeZero P.L] [NeZero a] in
lemma circle_integral {μ : Measure Sm} {G : Sm → ℂ → ℂ}
    (hg : ∀ ζ, Differentiable ℂ (G ζ))
    (hm : ∀ z, ‖z‖ ≤ 2 → Measurable fun ζ => G ζ z)
    {M : Sm → ℝ} (hi : Integrable M μ)
    (hM : ∀ᵐ ζ ∂μ, ∀ z, ‖z‖ ≤ 2 → ‖G ζ z‖ ≤ M ζ) :
    Integrable (fun ζ => deriv (G ζ) 0) μ ∧
      HasDerivAt (fun t : ℝ => ∫ ζ, G ζ t ∂μ) (∫ ζ, deriv (G ζ) 0 ∂μ) 0 := by
  let U := Metric.ball (0:ℂ) 1
  have hs : U ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ one_pos
  have hd : Measurable fun ζ => deriv (G ζ) 0 := by
    let V (ζ : Sm) (t : ℝ) := if ‖t‖ ≤ 2 then G ζ t else 0
    have hh (ζ) : HasDerivAt (V ζ) (deriv (G ζ) 0) 0 := by
      refine ((hg ζ 0).hasDerivAt.comp_ofReal).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) two_pos] with t ht
      simp only [Metric.mem_closedBall,dist_zero_right] at ht
      exact if_pos ht
    have hv : Measurable fun ζ => deriv (V ζ) 0 := by
      refine Jet.measurable_deriv_param (g := V) ?_ _ fun ζ => (hh ζ).differentiableAt
      intro t
      by_cases ht : ‖t‖ ≤ 2
      · simp only [V,if_pos ht]; exact hm t (by simpa using ht)
      simp only [V,if_neg ht]; exact measurable_const
    have hv' : (fun ζ => deriv (V ζ) 0) = fun ζ => deriv (G ζ) 0 := funext fun ζ => (hh ζ).deriv
    rwa [hv'] at hv
  have he : ∀ᶠ z in 𝓝 (0:ℂ), AEStronglyMeasurable (fun ζ => G ζ z) μ := by
    filter_upwards [hs] with z hz
    have hz' : ‖z‖ < 1 := by simpa [U] using hz
    exact (hm z (hz'.le.trans one_le_two)).aestronglyMeasurable
  have h₀ : Integrable (fun ζ => G ζ 0) μ :=
    hi.mono' (hm 0 (by simp)).aestronglyMeasurable (hM.mono fun _ h => h 0 (by simp))
  have hb : ∀ᵐ ζ ∂μ, ∀ z ∈ U, ‖deriv (G ζ) z‖ ≤ M ζ := by
    filter_upwards [hM] with ζ hζ
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [U] using hz
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z)
      one_pos (hg ζ).diffContOnCl (C := M ζ) ?_).trans_eq (div_one _)
    intro t ht
    have ht' : ‖t-z‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using ht
    exact hζ t (by linarith [norm_sub_norm_le t z])
  obtain ⟨h₁,h₂⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z ζ => G ζ z) (F' := fun z ζ => deriv (G ζ) z) hs he h₀
    hd.aestronglyMeasurable hb hi (ae_of_all _ fun ζ z _ => (hg ζ z).hasDerivAt)
  exact ⟨h₁, (show HasDerivAt (fun z : ℂ => ∫ ζ, G ζ z ∂μ)
    (∫ ζ, deriv (G ζ) 0 ∂μ) (↑(0:ℝ):ℂ) from by rw [Complex.ofReal_zero]; exact h₂).comp_ofReal⟩

include ha hφ hc hx room in
lemma integral_disk_derivative (k : ℕ) :
    let G := fun ζ => diskGas (a*P.L) A g m k x (down P.L ε φ + ζ)
    Integrable (fun ζ => deriv (G ζ) 0) (lawAt A a) ∧
      HasDerivAt (fun t : ℝ => ∫ ζ, G ζ t ∂lawAt A a) (∫ ζ, deriv (G ζ) 0 ∂lawAt A a) 0 := by
  obtain ⟨M,hM,hh⟩ := disk_majorant hc hx ha room k hφ
  exact circle_integral (fun _ => disk_entire _ A g m k x _)
    (fun z hz => disk_meas hc hx hz (ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)) room k _)
    hM hh

end
end ConformalPhi4.Volume
