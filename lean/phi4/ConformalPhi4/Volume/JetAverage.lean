import ConformalPhi4.Volume.Joint

/-! Integration along a periodic direction. A measurable cutoff in the
noise variable allows direct use of the smooth-line integral lemma. -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {X : Finset (Site a)} {b : ℝ} {φ f : Sm}

theorem jet_average (ha : 3 ≤ a) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (27*P.κ) (27*P.κ'))
    (G : Sm → Sm → ℂ) (hm : ∀ ψ, Measurable (G ψ)) (hb : 0 ≤ b)
    (hd : ∀ ψ ∈ periodicSet a, ∀ f, Direction A.S.rg.h X f →
      ∀ ζ ∈ periodicSet (↑(a*P.L):ℝ),
      let g := fun t : ℝ => G (ψ+t • f) ζ
      ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ b * wholeReg A X ψ ζ) :
    JetBd A.S.rg.h P.κ X (fun ψ => ∫ ζ, G ψ ζ ∂γ) (b * 2^(children P.L X).card) := by
  intro φ hp f hf
  let S := periodicSet (↑(a*P.L):ℝ)
  let g := fun ζ (t : ℝ) => S.indicator (G (φ+t • f)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t := (hm _).indicator (measurable_periodicSet _)
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ S
    · simp only [g,Set.indicator_of_mem hz]; exact (hd φ hp f hf ζ hz).1
    simp only [g,Set.indicator_of_notMem hz]; exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ b * wholeReg A X (φ+t • f) ζ := by
    by_cases hz : ζ ∈ S
    · have he := Jn_shift 9 (g ζ) t 0
      rw [add_zero] at he
      rw [← he]
      simp only [g,Set.indicator_of_mem hz,add_smul,← add_assoc]
      exact (hd _ (hf.line hp t) f hf ζ hz).2
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg hb (jr_pos ..).le
  have hdom (s : ℝ) : ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      Jn 9 (g ζ) t ≤ u ζ := by
    obtain ⟨u,hu,hu'⟩ := wholeReg_line ha law H X φ f s
    exact ⟨_,hu.const_mul b,fun ζ t ht => (h₃ ζ t).trans (mul_le_mul_of_nonneg_left (hu' _ _ ht) hb)⟩
  have heq : along (fun ψ => ∫ ζ, G ψ ζ ∂γ) φ f = fun t => ∫ ζ, g ζ t ∂γ := by
    funext t
    refine integral_congr_ae ?_
    filter_upwards [law.2.2.2.2] with ζ hz
    rw [side_shell ha,← Nat.cast_mul] at hz
    exact (Set.indicator_of_mem (show ζ ∈ S from hz) _).symm
  rw [heq]
  obtain ⟨hi,he⟩ := wholeReg_integral ha law H X φ
  refine ⟨(iter_integral h₁ h₂ hdom).1,(Jn_integral_le h₁ h₂ hdom 0 (hi.const_mul b)
    (fun ζ => by simpa only [zero_smul,add_zero] using h₃ ζ 0)).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hb

variable {K : Activities (a*P.L)} {k : Pol (a*P.L) ℝ} {ζ : Sm}

theorem shifted_jet (A : D.Dynamics P ε) (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (k Y))
    (hn : ∀ Y, 0 ≤ k Y) {Y : Finset (Site (a*P.L))} (hy : Y ⊆ children P.L X) :
    let g := fun t : ℝ => inNoise (L := P.L) ε (φ+t • f) K Y ζ
    ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ k Y * jr A Y (down P.L ε φ) ζ := by
  intro g
  have he : g = along (K Y) (down P.L ε φ+ζ) (down P.L ε f) := by
    funext t; simp only [g,inNoise,along,down_line,add_right_comm _ ζ]
  rw [he]
  have hh := down_add_periodic hp hz ε
  have he' : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  obtain ⟨h₁,h₂⟩ := hk Y _ hh _ ((hf.down P.odd he').subset hy)
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (jr_large A Y hh) (hn Y))⟩

end
end ConformalPhi4.Volume
