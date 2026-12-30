import ConformalQFT.TwistAgreeCopy

/-! Scalar readout. When the region is the centre, only connected
supports of size at most eight through that residue contribute. Their
ordinary lifts form the fixed finite set `sm L (block 0 0)`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (project block nextRegion Carries Supported Activities)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation

variable {a L : ℕ} [NeZero a] {D Y : Finset Blk} {W : Mark} {U : Activities (a*L)}

private lemma reduce_sum {N : ℕ} [NeZero N] (hN : 29 ≤ N) (hL : 1 ≤ L)
    (γ : Measure Sm) {U : Activities N} (hu : Supported U) (hc : Carries U center) :
    (∑ X ∈ (univ : Finset (Finset (Volume.Site N))).filter (fun X => X.card ≤ 8),
      ∫ ζ, U X ζ ∂γ) = ∑ Y ∈ sm L (block 0 0), ∫ ζ, U (project N Y) ζ ∂γ := by
  let l := block 0 0
  rw [← sum_image (f := fun X => ∫ ζ, U X ζ ∂γ) (Volume.project_inj_small hN hL l),
    Volume.project_small (by omega : 9 ≤ N) hL l]
  symm
  refine sum_subset ?_ ?_
  · intro X hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hx).1).2.2⟩
  intro X hx hX
  have hz : U X = 0 := by
    by_contra hn
    have h₁ : Cluster.Conn Volume.Adj X := by_contra fun ht => hn (hu X ht)
    have h₂ : Volume.residue N l ∈ X := by_contra fun ht =>
      hn (hc l (mem_singleton_self _) X ht)
    exact hX (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _),h₁,(mem_filter.mp hx).2⟩,h₂⟩)
  simp only [hz,Pi.zero_apply,integral_zero]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    (ho : Odd L) (hl : 43 ≤ L) (ha : Odd a) (hsize : 29 ≤ a)
    {ε κ c : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5))

omit [NeZero a] in
include hB hF hl hsize in
lemma charge_term (k : ℕ) (hy : Volume.Level Y)
    (hwin : InWindow a (nextRegion L Y) (nextRegion L Y)) (hw : Reads W)
    (hu : Same U W Y) :
    let S := actual hs hn ho he κ c
    (∫ ζ, U (project (a*L) Y) ζ ∂shell hs S k ha) = ∫ ζ, W Y ζ ∂S.P k := by
  intro S
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  obtain ⟨f,hf,he'⟩ := hwin.chart
  refine signed_average hs hB hF hn (power_interval he) ha ho hl (by omega) k hf
    (g := U (project (a*L) Y)) (g' := W Y) ⟨fun ζ hz => hu ζ (by rwa [Nat.cast_mul]),?_⟩
  have h := observe_mark hw hy (Volume.liftedRegion L (project a (nextRegion L Y)) f)
    (fun b hb y h => inside ho hf he' (Finset.Subset.refl _) (y := DCutoff.euclid y)
      ⟨b,hb,cb_sub_cube h⟩) 0
  simpa only [zero_add] using h

include hB hF hl hsize in
theorem charge_eq (g m : ℝ) (k : ℕ) (hu : Supported U) (hc : Carries U D)
    (hw : Reads W)
    (hwin : ∀ Y ∈ sm L (block 0 0), InWindow a (nextRegion L Y) (nextRegion L Y))
    (heq : ∀ Y ∈ sm L (block 0 0), Same U W Y) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    increment hs S k ha D U = charge L (layer S g m k) D W := by
  intro S inst
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  unfold increment charge
  by_cases h : D = center
  swap
  · rw [if_neg h,if_neg h]
  subst D
  rw [if_pos rfl,if_pos rfl]
  have hN : 29 ≤ a*L := hsize.trans (Nat.le_mul_of_pos_right _ ho.pos)
  refine (reduce_sum hN ho.pos (shell hs S k ha) hu hc).trans ?_
  refine sum_congr rfl fun Y hy => ?_
  have hY : Volume.Level Y := ((mem_sm_iff ho.pos).mp hy).1.2
  exact charge_term hs hB hF hn ho hl ha hsize he (κ := κ) (c := c) k hY
    (hwin Y hy) hw (heq Y hy)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
