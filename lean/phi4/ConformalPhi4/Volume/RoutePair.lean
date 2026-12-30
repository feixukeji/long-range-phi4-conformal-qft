import ConformalPhi4.Volume.RouteSingle

/-! Exact two-insertion evolution. At each step the merged insertion
is sent through the remaining shells by the same one-mark recursion. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Tiling Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {q n k : ℕ} {B B' : Finset Blk} {j : E3 → ℝ}

def payoff₂ (A : D.Dynamics P ε) (g m : ℝ) (q : ℕ) :
    (k : ℕ) → ℕ → (E3 → ℝ) → Activities (sideAt P.L q k) → Activities (sideAt P.L q k) → ℂ
  | 0, n, _, w, w' => pairRatio (q+3) A g m n w w'
  | k+1, n, j, w, w' =>
    let a := sideAt P.L q k
    let l := nextSource P.L (scalingDimension ε) j
    payoff₂ A g m q k (n+1) l (torusOne a A g m n j w) (torusOne a A g m n 0 w') +
      payoff₁ A g m q k (n+1) l (torusMerge a A g m n j w w')

lemma density₂_zero (A : D.Dynamics P ε) (g m : ℝ) (n q : ℕ) (j : E3 → ℝ)
    (w w' : Activities (q+3)) :
    density₂ (q+3) A g m n j w w' 0 / density₀ (q+3) A g m n 0 = pairRatio (q+3) A g m n w w' := by
  have hz : smearSource j 0 = 0 := by simp [smearSource]
  rw [density₂,hz,Complex.ofReal_zero,Complex.exp_zero,one_mul]; rfl

theorem Carries.merged {w w' : Activities (a*P.L)} (hw : Carries w B) {y : Site (a*P.L)}
    (hy : At y w') (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) :
    Carries (torusMerge a A g m n j w w') (nextRegion P.L B) := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  intro Y hn
  funext φ
  have hk := weight_at A φ j (hw u hu)
  have hl : At y (inNoise (L := P.L) ε φ w') := by
    intro X hX; funext ζ; simp [inNoise,hy X hX]
  rw [torusMerge]
  exact (Slice.joint_at _ _ _ hk hl).1 Y (by rw [← residue_up]; exact hn)

variable (room : TerminalRoom A) (hc : A.Critical g m) (hq : 29 ≤ q+3)
  (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
include room hc hq H he

theorem route₂ (k n : ℕ) {w w' : Activities (sideAt P.L q k)}
    (hb : IsPoly P.L 0 B) (hb' : IsPoly P.L 0 B') (hj : Located B j)
    (hw : Controlled (2*P.κ) w) (hu : Controlled (2*P.κ) w')
    (hx : Carries w B) (hy : Carries w' B') :
    Route A q k (density₂ (sideAt P.L q k) A g m n j w w')
      (gainAll A q k j * vacAll A g m q n k * payoff₂ A g m q k n j w w') := by
  induction k generalizing n j B B' with
  | zero =>
    rw [Route,payoff₂,gainAll,one_mul,vacAll]
    erw [← density₂_zero A g m n q j w w']
    exact (mul_div_cancel₀ _ (show density₀ (q+3) A g m n 0 ≠ 0 from terminal_ne room hc n hq)).symm
  | succ k ih =>
    have ha := hq.trans (sideAt_ge P.odd.pos q k)
    obtain ⟨x,hX⟩ := hb.1.1
    obtain ⟨y,hY⟩ := hb'.1.1
    have hs := hx.source P.odd hj
    have ht := hy.source P.odd (located_zero B')
    have hk : P.κ ≤ 2*P.κ := by linarith [P.κp]
    have hl := (torusOne_controlled ha hc n H he hw hj.1 hs).mono hk
    have hr := (torusOne_controlled ha hc n H he hu (located_zero B').1 ht).mono hk
    have hm := (torusMerge_controlled ha hc n H he hw hu hj.1 hs).mono hk
    have h₁ := next_poly (P := P) P.odd hb
    have h₂ := next_poly (P := P) P.odd hb'
    have h₃ := hj.next P.odd (scalingDimension ε)
    have h₄ := ih (n+1) h₁ h₂ h₃ hl hr (hx.one _ _ _ _ _) (hy.one _ _ _ _ _)
    have h₅ := route₁ room hc hq H he k (n+1) h₁ h₃ hm (hx.merged (hy y hY) _ _ _ _ _)
    rw [gainAll,vacAll,payoff₂]
    have eq (a b c d e f : ℂ) : a*b*(c*d)*(e+f) = a*c*(b*d*e+b*d*f) := by ring
    rw [eq]
    exact (h₄.add h₅).advance _
      (fun _ hp => int₂ ha hc n H he hp hw hu hj.1 hs (hx x hX) (hy y hY))
      (fun _ hp => density₂_step ha hc n H he hp hw hu hj.1 hs (hx x hX) (hy y hY))

theorem run₂ (k n : ℕ) {w w' : Activities (sideAt P.L q k)}
    (hb : IsPoly P.L 0 B) (hb' : IsPoly P.L 0 B') (hj : Located B j)
    (hw : Controlled (2*P.κ) w) (hu : Controlled (2*P.κ) w')
    (hx : Carries w B) (hy : Carries w' B') :
    run A q k (density₂ (sideAt P.L q k) A g m n j w w') /
      run A q k (density₀ (sideAt P.L q k) A g m n) = gainAll A q k j * payoff₂ A g m q k n j w w' := by
  rw [(route₂ room hc hq H he k n hb hb' hj hw hu hx hy).value,(route₀ hc hq H he n k).value,
    mul_right_comm,mul_div_cancel_right₀ _ (vacAll_ne room hc hq n k)]

end
end ConformalPhi4.Volume
