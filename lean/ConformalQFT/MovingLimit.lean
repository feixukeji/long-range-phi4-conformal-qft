import ConformalQFT.Autonomous
import ConformalQFT.ShellData

/-! All depths tend to the same fixed point. The convergence of the
jets is joint in the varying fields and their directions. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
set_option Elab.async false

lemma approach_of_ultra {u : ℕ → State} {v : Bulk}
    (h : ∀ {ι : Type} {U : Ultrafilter ι} {k : ι → ℕ}, Tendsto k (U : Filter ι) atTop →
      Approaches (U : Filter ι) (fun i => u (k i)) v) :
    Approaches atTop u v := by
  refine ⟨(tendsto_iff_ultrafilter ..).mpr (fun U hu => (h (U := U) (tendsto_id.mono_left hu)).1),
    (tendsto_iff_ultrafilter ..).mpr (fun U hu => (h (U := U) (tendsto_id.mono_left hu)).2.1),
    fun X j hj x y => ?_⟩
  refine (tendsto_iff_ultrafilter ..).mpr fun U hu => ?_
  have ht := tendsto_fst.mono_left hu
  have hv := tendsto_snd.mono_left hu
  exact ((h (U := U) ht).2.2 X).test tendsto_id hj hv.fst_nhds hv.snd_nhds

lemma input_bulk_inj (w : WeightedKernels) : Function.Injective (fun v : Bulk => v.input w) := by
  rintro ⟨g,m,R⟩ ⟨g',m',R'⟩ h
  simp only [Bulk.input,StepInput.mk.injEq,true_and] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

def six (s : RG) : RG := {s with σ := 6, hσ := by decide}

def endStage (s : RG) (F : ℝ → ℝ) : Stage :=
  ⟨F,s.L,s.ε,s.κ,s.c,0,s.gbar,s.ε⟩

variable {s : RG} {w : WeightedKernels}

lemma lift_bulk {F : ℝ → ℝ} {v : Bulk} (hv : v.InRange (endStage s F))
    (hr : RealKernelData w.data) (hw : w.kernelNorm ≤ 1/4*s.cw) :
    Quarter (six s) (v.input w) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hv
  exact quarter_of_bounds (six s) (v.input w) h₁ h₂ h₃ h₄ h₅ h₆ h₇ hr hw

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power s.ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (he : s.ε ∈ Ioc (0:ℝ) (1/5)) (hl : 1 < (s.L:ℝ))
    (hw : RepresentsKernel F (power s.ε) u w)
    (hk : s.κ ∈ Ioc 0 (patch_cost hs hr hB hF hn).choose)
    (hk' : s.κ ∈ Ioc 0 (probe_limit hs hr hB hF hn).choose)
    (J : (six s).Shell)
    (hD : J.D.cov = continuumCov F (power s.ε))
    (hP : Shell.Gaussian (Band.band F (power s.ε) s.L) J.M.P)
    (hfix : s.gbar = fixed F s.L s.ε) (hh : 1 ≤ s.h)
    (hkr : RealKernelData w.data) (hkn : w.kernelNorm ≤ 1/4*s.cw)

include hu hz hl hw hk hk' hD hP hfix hh hkr hkn in
private theorem lift_limit (hb : (six s).Box)
    {ι : Type} {U : Ultrafilter ι} {k : ι → ℕ} (ht : Tendsto k (U : Filter ι) atTop)
    {N g m : ℝ} (hc : (actual hs hn s.odd he s.κ s.c).CriticalOrbit N g m) :
    ∃ v : ℤ → Bulk, (∀ j, (v j).InRange (endStage s F) ∧ Quarter (six s) ((v j).input w) ∧
        advanceRG J ((v j).input w) = (v (j+1)).input w) ∧
      Approaches (U : Filter ι) (fun i => (actual hs hn s.odd he s.κ s.c).run g m (k i)) (v 0) := by
  let S := actual hs hn s.odd he s.κ s.c
  have h₀ : S.late 0 = endStage s F := by simp only [S,actual,System.late,endStage,hfix]
  have hq : 1/4*(S.late 0).q < (S.late 0).x := by
    rw [h₀]
    change 1/4*s.a < s.gbar
    linarith [show 2*s.a ≤ s.gbar/2 from hb.quartic,s.gp]
  have hh' : 1 ≤ (S.late 0).h := by rw [h₀]; exact hh
  have hv : CovarianceKernels s.L s.ε (continuumCov F (power s.ε)) J.v := by
    rw [← hD]; exact J.hv
  let _ : IsProbabilityMeasure J.M.P := J.M.probability
  obtain ⟨v,H⟩ := two_sided hs hr hB hF hn hu hz he s.odd hl hw hv hP hk hk' ht hh' hq hc
  refine ⟨v,fun j => ?_,?_⟩
  · obtain ⟨hv,_,heq⟩ := H j
    rw [← hD] at heq
    have hv' : (v j).InRange (endStage s F) := h₀ ▸ (show (v j).InRange (S.late 0) from hv)
    exact ⟨hv',lift_bulk hv' hkr hkn,heq⟩
  · simpa only [System.offset,add_zero,Int.toNat_natCast] using (H 0).2.1

include hu hz hl hw hk hk' hD hP hfix hh hkr hkn in
theorem common_limit {D A C : ℝ} (hb : (six s).Budget J.av D A C)
    (hsmall : Small s.L s.ε (max (4*A) C) C)
    {N g m : ℝ} (hc : (actual hs hn s.odd he s.κ s.c).CriticalOrbit N g m) :
    let S := actual hs hn s.odd he s.κ s.c
    ∃ v : Bulk, v.InRange (endStage s F) ∧ Quarter (six s) (v.input w) ∧
      advanceRG J (v.input w) = v.input w ∧
      ∀ N' g' m', S.CriticalOrbit N' g' m' → Approaches atTop (S.run g' m') v := by
  intro S
  have H := @lift_limit s w K F B u hs hr hB hF hn hu hz he hl hw hk hk' J hD hP hfix hh hkr hkn hb.box
  obtain ⟨v,hv,_⟩ := H (U := Ultrafilter.of atTop) (tendsto_id.mono_left (Ultrafilter.of_le _)) hc
  have h₁ (j) := (hv j).2
  refine ⟨v 0,(hv 0).1,(h₁ 0).1,(h₁ 0).2.trans
    (autonomous_unique hb hsmall _ _ h₁ h₁ _ 0),?_⟩
  intro N' g' m' hc'
  refine approach_of_ultra fun {ι U k} ht => ?_
  obtain ⟨v',hv',hu'⟩ := H ht hc'
  have heq := input_bulk_inj w (autonomous_unique hb hsmall _ _ (fun i => (hv' i).2) h₁ 0 0)
  exact heq ▸ hu'

end
end ConformalQFT.Lattice.Moving
