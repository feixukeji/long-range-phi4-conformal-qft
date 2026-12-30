import ConformalPhi4.Volume.Triple

/-! An anchored weight needs only one normalized cubic moment. -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {X : Finset (Site a)} {b : ℝ} {φ f : Sm}

structure CubeBound (γ : Measure Sm) (r : Sm → ℝ) : Prop where
  lower : ∀ ζ, 1 ≤ r ζ
  finite : Integrable (fun ζ => r ζ ^ 3) γ
  bound : (∫ ζ, r ζ ^ 3 ∂γ) ≤ 2

theorem marked_average (ha : 3 ≤ a) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ'))
    {Y : Finset (Site (a*P.L))} (hy : Y ⊆ children P.L X)
    {r : Sm → ℝ} (hr : CubeBound γ r)
    (G : Sm → Sm → ℂ) (hm : ∀ ψ, Measurable (G ψ)) (hb : 0 ≤ b)
    (hd : ∀ ψ ∈ periodicSet a, ∀ f, Direction A.S.rg.h X f →
      ∀ ζ ∈ periodicSet (↑(a*P.L):ℝ),
      let g := fun t : ℝ => G (ψ+t • f) ζ
      ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ b * (r ζ * jr A Y (down P.L ε ψ) ζ ^ 2)) :
    JetBd A.S.rg.h P.κ X (fun ψ => ∫ ζ, G ψ ζ ∂γ) (b * (3*2^Y.card)) := by
  intro φ hp f hf
  let S := periodicSet (↑(a*P.L):ℝ)
  let g := fun ζ (t : ℝ) => S.indicator (G (φ+t • f)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t := (hm _).indicator (measurable_periodicSet _)
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ S
    · simp only [g,Set.indicator_of_mem hz]; exact (hd φ hp f hf ζ hz).1
    simp only [g,Set.indicator_of_notMem hz]; exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ b * (r ζ^3 + jr A Y (down P.L ε (φ+t • f)) ζ ^ 3) := by
    by_cases hz : ζ ∈ S
    · have he := Jn_shift 9 (g ζ) t 0
      rw [add_zero] at he
      rw [← he]
      simp only [g,Set.indicator_of_mem hz,add_smul,← add_assoc]
      exact (hd _ (hf.line hp t) f hf ζ hz).2.trans
        (mul_le_mul_of_nonneg_left (cubic_bound (zero_le_one.trans (hr.lower ζ)) (jr_pos ..).le) hb)
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg hb (add_nonneg (pow_nonneg (zero_le_one.trans (hr.lower ζ)) _)
      (pow_nonneg (jr_pos ..).le _))
  have hdom (s : ℝ) : ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      Jn 9 (g ζ) t ≤ u ζ := by
    obtain ⟨u,hu,hu'⟩ := jr_cube_line ha law H hy φ f s
    exact ⟨_,(hr.finite.add hu).const_mul b,fun ζ t ht => (h₃ ζ t).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hu' _ _ ht)) hb)⟩
  have heq : along (fun ψ => ∫ ζ, G ψ ζ ∂γ) φ f = fun t => ∫ ζ, g ζ t ∂γ := by
    funext t
    refine integral_congr_ae ?_
    filter_upwards [law.2.2.2.2] with ζ hz
    rw [side_shell ha,← Nat.cast_mul] at hz
    exact (Set.indicator_of_mem (show ζ ∈ S from hz) _).symm
  rw [heq]
  obtain ⟨hi,he⟩ := jr_cube_integral ha law H hy φ
  refine ⟨(iter_integral h₁ h₂ hdom).1,(Jn_integral_le h₁ h₂ hdom 0 ((hr.finite.add hi).const_mul b)
    (fun ζ => by simpa only [Pi.add_apply,zero_smul,add_zero] using h₃ ζ 0)).trans ?_⟩
  rw [integral_const_mul,Pi.add_def,integral_add hr.finite hi,mul_assoc b,mul_assoc (3:ℝ)]
  refine mul_le_mul_of_nonneg_left ((add_le_add hr.bound he).trans ?_) hb
  have hh : 1 ≤ reg P.κ X φ := one_le_prod (fun i _ => siteG_one P.κp.le φ i)
  linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := Y.card) (one_le_two (α := ℝ))) hh]

end
end ConformalPhi4.Volume
