import ConformalPhi4.Volume.Growth

/-! Products under a shell integral. A cubic moment of the external
weight suffices for a compatible product with regulator twice as large. -/
open MeasureTheory Finset ProbabilityTheory Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS BMS.FluctuationLaw Cluster Polymer Classical

local instance (priority := high) noiseEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

def NoiseBound (a : ℕ) (_A : D.Dynamics P ε) (r : Sm → ℝ)
    (K : Sm → Activities (a*P.L)) : Prop :=
  ∀ Y, ∃ b : ℝ, 0 ≤ b ∧ ∀ φ ∈ periodicSet a, ∀ ζ ∈ periodicSet (↑(a*P.L):ℝ),
    ‖K φ Y ζ‖ ≤ b * r ζ * reg (2*P.κ) Y (down P.L ε φ + ζ)

variable {r : Sm → ℝ} {K J : Sm → Activities (a*P.L)}

omit [NeZero a] [NeZero P.L] in
lemma NoiseBound.add (h : NoiseBound a A r K) (h' : NoiseBound a A r J) :
    NoiseBound a A r (K+J) := by
  intro Y
  obtain ⟨b,hb,hb'⟩ := h Y
  obtain ⟨c,hc,hc'⟩ := h' Y
  refine ⟨b+c,by positivity,fun φ hp ζ hz => (norm_add_le _ _).trans ?_⟩
  rw [add_mul,add_mul]
  exact add_le_add (hb' φ hp ζ hz) (hc' φ hp ζ hz)

omit [NeZero a] [NeZero P.L] in
lemma down_add_periodic {φ ζ : Sm} (hp : φ ∈ periodicSet a)
    (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) (ε : ℝ) :
    down P.L ε φ + ζ ∈ periodicSet (↑(a*P.L):ℝ) := by
  rw [Nat.cast_mul] at hz ⊢
  exact fun x z => congrArg₂ (· + ·) (down_periodic P.odd.pos hp ε x z) (hz x z)

omit [NeZero a] [NeZero P.L] in
lemma Controlled.noise_bound {w : Activities (a*P.L)} (hw : Controlled (2*P.κ) w)
    (hr : ∀ ζ, 1 ≤ r ζ) :
    NoiseBound a A r (fun φ => inNoise (L := P.L) ε φ w) := by
  intro Y
  obtain ⟨b,hb,h⟩ := hw.2 Y
  exact ⟨b,hb,fun φ hp ζ hz => (h _ (down_add_periodic hp hz ε)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb (hr ζ)) (reg_pos ..).le)⟩

omit [NeZero a] [NeZero P.L] in
lemma Controlled.weighted_bound {w : Activities (a*P.L)} (hw : Controlled (2*P.κ) w)
    {j : E3 → ℝ} (hr : ∀ ζ, ‖normalized (lawAt A a) j ζ‖ ≤ r ζ) :
    NoiseBound a A r (fun φ => weighted A a j φ w) := by
  intro Y
  obtain ⟨b,hb,h⟩ := hw.2 Y
  refine ⟨b,hb,fun φ hp ζ hz => ?_⟩
  unfold weighted
  dsimp only
  rw [Pi.mul_apply,norm_mul,mul_comm b,mul_assoc]
  exact mul_le_mul (hr ζ) (h _ (down_add_periodic hp hz ε)) (norm_nonneg _)
    ((norm_nonneg _).trans (hr ζ))

omit [NeZero a] [NeZero P.L] in
lemma NoiseBound.product (h : NoiseBound a A r K)
    (S : Finset (Finset (Site (a*P.L)))) (hd : PW (Apart Adj) id S) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ φ ∈ periodicSet a, ∀ ζ ∈ periodicSet (↑(a*P.L):ℝ),
      ‖(∏ Y ∈ S, K φ Y) ζ‖ ≤ b * r ζ ^ S.card * reg (2*P.κ) (U S) (down P.L ε φ + ζ) := by
  choose b hb he using h
  refine ⟨∏ Y ∈ S, b Y,prod_nonneg fun _ _ => hb _,fun φ hp ζ hz => ?_⟩
  rw [Finset.prod_apply,norm_prod,reg_U hd,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun Y _ => he Y φ hp ζ hz)

omit [NeZero a] in
lemma reg_pow (κ : ℝ) (Y : Finset (Site a)) (φ : Sm) (n : ℕ) :
    reg κ Y φ ^ n = reg ((n:ℝ)*κ) Y φ := by
  simp only [reg,← prod_pow,siteG,G,← Real.exp_nat_mul,mul_assoc]

lemma cubic_bound {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) : r * b^2 ≤ r^3 + b^3 := by
  rcases le_total r b with h|h
  · exact (mul_le_mul_of_nonneg_right h (sq_nonneg b)).trans
      (by rw [← pow_succ']; exact le_add_of_nonneg_left (by positivity))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h _) hr).trans
      (by rw [← pow_succ']; exact le_add_of_nonneg_right (by positivity))

omit [NeZero a] [NeZero P.L] in
theorem source_powers (law : ShellLaw D (scalingDimension ε) a P.L γ)
    {j : E3 → ℝ} (hj : Ward1.BC j) (n : ℕ) :
    Integrable (fun ζ => (1 + ‖normalized γ j ζ‖)^n) γ := by
  have := law.1
  obtain ⟨hg,hz,_⟩ := smear_gaussian P.odd.pos law hj
  have he (ζ) : ‖normalized γ j ζ‖ ^ n =
      Real.exp (Var[smearSource j;γ] * ((n:ℝ)^2 - n)/2) *
        Source.factor γ (smearSource j) n ζ := by
    rw [normalized,Complex.norm_exp,← Real.exp_nat_mul,Source.factor,← Real.exp_add]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.div_ofNat_re]
    congr 1; ring
  have hi : Integrable (fun ζ => ‖normalized γ j ζ‖^n) γ := by
    simp_rw [he]; exact (Source.factor_mean hg hz _).1.const_mul _
  have hm : Measurable (normalized γ j) :=
    ((smearSource_measurable hj).complex_ofReal.sub_const _).cexp
  refine (((integrable_const (1:ℝ)).add hi).const_mul ((2:ℝ)^n)).mono'
    ((measurable_const.add hm.norm).pow_const _).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total ‖normalized γ j ζ‖ 1 with h|h
  · exact (pow_le_pow_left₀ (by positivity) (show 1 + ‖normalized γ j ζ‖ ≤ 2 by linarith) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity)
      (show 1 + ‖normalized γ j ζ‖ ≤ 2 * ‖normalized γ j ζ‖ by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end
end ConformalPhi4.Volume
