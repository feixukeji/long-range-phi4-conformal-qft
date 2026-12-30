import ConformalQFT.SpinMirror
import ConformalQFT.SpinTransfer
import ConformalQFT.Statement

/-! The critical scaling theorem supplies an alternative route to
reflection positivity, using site reflections in free lattice volumes. -/
open MeasureTheory Set
namespace ConformalQFT
open ConformalPhi4

lemma power_range {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) (1/5)) : power ε ∈ Ioo (0:ℝ) 1 := by
  unfold power
  constructor <;> linarith [hε.1,hε.2]

lemma dim_range {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) (1/5)) : dim ε ∈ Ioo (1/50:ℝ) 1 := by
  unfold dim
  constructor <;> linarith [hε.1,hε.2]

theorem Lattice.Free.reflection {s g m Δ : ℝ} {π : Lattice.State} {ν : Law}
    [IsProbabilityMeasure ν] (hf : Lattice.Free s g m π)
    (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hw : Lattice.ScalingLimit Δ π ν) (hi : IsScaleInvariantField Δ ν) :
    ReflectionPositive ν := by
  have := hf.1
  exact (hf.positive hs hg).scaling Lattice.mirror_involutive Lattice.mirror_embed hw hi

theorem LatticeStatement.reflection {ν : ℝ → Law} {S : ℝ → Moments} {e : ℝ}
    (h : LatticeStatement ν e) (hc : Continuum ν S e) (he : e ≤ 1/5) :
    ReflectionStatement ν e := by
  obtain ⟨g₀,hg₀,hl⟩ := h
  obtain ⟨g,hg⟩ := exists_between hg₀
  intro ε hε
  obtain ⟨m,_,_,π,_,_,hf,_,_,_,_,_,hw⟩ := hl ε hε g hg
  obtain ⟨hp,⟨hi,_⟩,_⟩ := hc.2.1 ε hε
  exact hf.reflection (power_range ⟨hε.1,hε.2.trans he⟩) hg.1 hw hi

end ConformalQFT
