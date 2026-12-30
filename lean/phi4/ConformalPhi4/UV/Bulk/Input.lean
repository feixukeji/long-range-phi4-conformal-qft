import ConformalPhi4.UV.Tracks
import ConformalPhi4.WardBulkSpare

/-! 同一磨光输入分别送入两组协方差。只需要正层上的 Wick 核有界。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open DCutoff BMS Tiling
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ)

abbrev input := stepInputK P.L 0 (J.D.C : E3 → ℝ) (O.x k)
abbrev output := concreteK P.L P.odd (scalingDimension ε) J.D.cov J.M.P id (O.x k)

theorem finite : FiniteKernel (O.x k).w := by
  induction k with
  | zero => rw [O.init_w]; exact FiniteKernel.zero
  | succ k ih =>
    rw [O.step]
    exact (FiniteKernel.covariance (D := (O.J k).D) P.odd.pos (O.J k).hv).add
      (ih.dilate P.L1.le (scalingDimension ε))

theorem estimate :
    LocalEstimates N.K₁ P.K₀ P.Kv P.CL P.A P.κ P.κ' P.c (1/8) P.G
      6 P.L (by decide) ε O.S.gbar 0 J.D J.M :=
  (P.est ε ⟨O.S.sm.range.1,O.S.sm.bms⟩ _ O.S.coupling_range J.D J.M).1

theorem trace {X : Finset Blk} {i : ℕ} (hx : ∀ x ∈ X, x.lev = i) :
    TraceBound O.S.rg.σ O.S.rg.hσ X :=
  (estimate O (O.J 0)).traceBound P.κp.le hx
    (mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))

def bounded := ∃ b, ∀ x, |(J.D.C:E3 → ℝ) x| ≤ b

variable (hc : bounded O J)
include hc

theorem bound (X : Finset Blk) :
    MemLp (fun z : E3 × E3 => ((J.D.C : E3 → ℝ) (z.1-z.2) : ℂ)) ∞
      (volume.restrict (tX X)) := by
  obtain ⟨b,hb⟩ := hc
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
    ((sm_cont J.D.C).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      b (Eventually.of_forall fun z => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hb _

theorem represents :
    ∃ K : ∀ X, Activity O.S.rg.σ O.S.rg.hσ X, (fun X => (K X).toFun) = input O J k := by
  have h (X : Finset Blk) : Regular (input O J k X) := by
    by_cases hx : IsPoly P.L 0 X
    · have ht := trace O hx.2
      have hq := ht.localQ_regular (L := P.L) 0 (O.x k).g (finite O k) (bound O J hc X)
      have hr : Regular ((O.x k).R X) := (O.adm k).regular X hx
      exact (hq.mul (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp).add hr
    · have hz := stepInputK_supported (J.D.C:E3 → ℝ) (u := O.x k) (O.adm k).support
      rw [show input O J k X = fun _ => 0 from funext (hz _ hx)]
      exact Regular.const _
  exact ⟨fun X => (h X).choose,funext fun X => (h X).choose_spec⟩

theorem input_bounds (he : P.A * ε ≤ 1) :
    let b := O.S.gbar
    let K := input O J k
    globalFieldNorm P.L 0 0 O.S.rg.h P.κ K ≤
      ENNReal.ofReal (P.CL * b^(1/2:ℝ)) + ENNReal.ofReal (P.A * b^(3/4-ηB)) ∧
    globalZeroNorm P.L 0 0 O.S.rg.t K ≤
      ENNReal.ofReal (P.CL * b^2) + ENNReal.ofReal (P.A * b^(11/4-ηB)) := by
  intro b K
  let u := O.x k
  let Q := fun X (φ : BMS.Field O.S.rg.σ O.S.rg.hσ X) =>
    localQ P.L 0 u.g (J.D.C:E3 → ℝ) u.w φ *
      Complex.exp (-potential Set.univ u.g u.m ((J.D.C:E3 → ℝ) 0) φ)
  have hq (X) (hx : IsPoly P.L 0 X) : Regular (Q X) := by
    have ht := trace O hx.2
    exact (ht.localQ_regular 0 u.g (finite O k) (bound O J hc X)).mul
      (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hu := O.adm k
  obtain ⟨hf,hz⟩ := (estimate O J).qBound 0 u.g u.m u.w (O.coupling6 he k) hu.kernels
  constructor
  · let F := fun X (f : BMS.Field O.S.rg.σ O.S.rg.hσ X → ℂ) => fieldNorm O.S.rg.h P.κ f
    refine le_trans (b := polymerNorm P.L 0 0 ((fun X => F X (Q X)) + (fun X => F X (u.R X))))
      (polymerNorm_mono_poly fun X hx => ?_)
      ((polymerNorm_add_le _ _ _ _ _).trans (add_le_add hf hu.activity))
    obtain ⟨U,hU⟩ := hq X hx
    obtain ⟨V,hV⟩ := hu.regular X hx
    change fieldNorm _ _ (fun φ => Q X φ + u.R X φ) ≤ F X (Q X) + F X (u.R X)
    change V.toFun = u.R X at hV
    rw [← hU,← hV]
    exact fieldNorm_add_le _ _ U V
  · let F := fun X (f : BMS.Field O.S.rg.σ O.S.rg.hσ X → ℂ) => zeroFieldNorm O.S.rg.t f
    refine le_trans (b := polymerNorm P.L 0 0 ((fun X => F X (Q X)) + (fun X => F X (u.R X))))
      (polymerNorm_mono_poly fun X hx => ?_)
      ((polymerNorm_add_le _ _ _ _ _).trans (add_le_add hz hu.zeroActivity))
    obtain ⟨U,hU⟩ := hq X hx
    obtain ⟨V,hV⟩ := hu.regular X hx
    change zeroFieldNorm _ (fun φ => Q X φ + u.R X φ) ≤ F X (Q X) + F X (u.R X)
    change V.toFun = u.R X at hV
    rw [← hU,← hV]
    exact fieldJet_add_le U V _ _

end
end ConformalPhi4.Flow.FC.UV.Bulk
