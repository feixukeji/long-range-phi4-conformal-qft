import ConformalPhi4.UV.Marked.Diagonal
import ConformalPhi4.UV.Marked.Uniform

/-! 实矩比较已经蕴含所需的一致有界性。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {g m : ℝ} {ν : UV.Law} {t : ℝ → ℝ}

theorem ScalarLimit.bounded (h : ScalarLimit H O ν) (hs : SmallPatch P.L) (he : 0 < e) :
    Bounded H O :=
  (probeBounds_of_tendsto fun a => ⟨_,h _ (kernel_ball.smul a).compact⟩).bounded hs he

theorem Compare.bounded (h : Compare H O D g m) (ht : TorusLimit D P.L e g m ν)
    (hg : 0 < g) (hs : SmallPatch P.L) (he : 0 < e) : Bounded H O :=
  ((ht.iff hg).mp h).bounded hs he

def ComparisonOnly (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {W : Thresholds P} {w : Weights} (H : Ready W w ε)
    (O : Orbit P ε), O.S.D.g = t ε • D.bump → 0 < O.g → O.Ten →
    ∀ (ht : 0 < t ε) (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
      let g := (bump D (t ε) ht).center P.L ε
      B.Critical g m → Tracks O B g m →
        Compare H O (bump D (t ε) ht) g m

theorem comparison_iff_real (H₉ : BMSEstimatesOrder 9) (hs : Shape D t) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P →
      (ComparisonOnly D t P ↔ RealEstimates D t P) := by
  filter_upwards [reference_torus (N := N) H₉ hs,small_patch] with L hl hsmall P hP hp
  constructor
  · intro h
    filter_upwards [h,hl P hP hp,self_mem_nhdsWithin] with ε hε ht he
    intro W w H O hd hg hT ha B m g hc htr
    have hu := hε H O hd hg hT ha B m hc htr
    obtain ⟨ν,hν⟩ := ht ha B m hc
    exact ⟨hu.bounded hν B.S.pos (hP.symm ▸ hsmall) he,hu⟩
  intro h
  filter_upwards [h] with ε hε
  intro W w H O hd hg hT ha B m g hc htr
  exact (hε H O hd hg hT ha B m hc htr).2

theorem scalar_iff_ir {π : ℕ → UV.Law} (hp : MeshLaw O π) :
    ScalarLimit H O ν ↔ ∀ f : Test, HasCompactSupport f →
      Tendsto (fun n => Abstract.lap (π n) f) atTop (𝓝 (Abstract.lap ν f)) := by
  have hh (f : Test) (hf : HasCompactSupport f) :
      (fun n => Abstract.lap (π n) f) = fun n => bareLimit H O n f :=
    funext fun n => (laplace_ir H hp n hf).2
  exact ⟨fun h f hf => by rw [hh f hf]; exact h f hf,fun h f hf => by rw [← hh f hf]; exact h f hf⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
