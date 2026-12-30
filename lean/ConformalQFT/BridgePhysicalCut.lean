import ConformalQFT.BridgeRead
import ConformalPhi4.Volume.CutLaw
import ConformalPhi4.Limit.Moments

/-! Identification at a fixed cutoff. The periodic band has side
`(q+3)*L^l`; the Wick constant is that of the full incoming covariance. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

theorem reference_band {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε) (n : ℕ) (x : R3) :
    DCutoff.eval (bandOf P.L ε n A.J.D.C A.J.D.C) x =
      D.P (dim ε) ((P.L:ℝ)^n)⁻¹ 1 x := by
  have hd : 1 ≤ 2*dim ε := by unfold dim; linarith [A.S.small.range.2]
  change (A.J.D.C : E3 → ℝ) (WithLp.ofLp x) - ((P.L:ℝ)^n)^(-(2*dim ε)) *
    (A.J.D.C : E3 → ℝ) (((P.L:ℝ)^n)⁻¹ • WithLp.ofLp x) = _
  rw [A.wick,sub_eq_iff_eq_add]
  exact D.autonomous_split hd (pow_pos (zero_lt_one.trans P.L1) n) x

namespace Physical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε b m : ℝ}
  (A : D.Dynamics P ε) {n l q : ℕ} {γ : Measure Sm} {ν : ConformalQFT.Law}
  {f : Test} {z : ℂ} {d : ℝ}

lemma gaussian (h : BandLaw P.L ε l A.J.D.C A.J.D.C (q+3) γ) :
    D.Gaussian (dim ε) P.L l q γ := by
  rw [BandLaw,Nat.cast_add,Nat.cast_ofNat] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
  intro x y
  rw [h.2.2.2.1]
  exact tsum_congr fun _ => reference_band A l _

variable [NeZero P.L]

lemma bare_eq (b m : ℝ) (q l : ℕ) (φ : Sm) :
    bare b m ((A.J.D.C : E3 → ℝ) 0) ((q+3)*P.L^l) φ =
      (Real.exp (-D.V (dim ε) b m (DCutoff.side P.L l q) φ) : ℂ) := by
  have hc : (A.J.D.C : E3 → ℝ) 0 = D.P (dim ε) 0 1 0 := Volume.wick_eq A
  have he := Volume.bare_Z (a := (q+3)*P.L^l) D (dim ε) b m φ
  rw [Volume.Z,Volume.gas_empty_activity,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] at he
  rw [hc]
  exact he

lemma ratio_eq (hb : 0 < b) (hf : HasCompactSupport f)
    (h : D.IsCut (dim ε) b m P.L n l q ν)
    (hg : BandLaw P.L ε (n+l) A.J.D.C A.J.D.C (q+3) γ) :
    ratio P.L ε n (n+l) b m A.J.D.C f (q+3) γ = (Abstract.lap ν f : ℂ) := by
  let a := DCutoff.side P.L (n+l) q
  let j := Volume.bareSource ((P.L:ℝ)^n) (dim ε) f
  have hw (φ : Sm) : weighted P.L ε n b m ((A.J.D.C : E3 → ℝ) 0) f ((q+3)*P.L^(n+l)) φ =
      (Volume.gibbs D (dim ε) b m a j φ : ℂ) := by
    rw [weighted,bare_eq A,Volume.gibbs,Real.exp_add,Complex.ofReal_mul,mul_comm]
    rfl
  rw [Abstract.lap,(Volume.cut_laplace P.odd.pos hb h (gaussian A hg) hf).2,Complex.ofReal_div,
    ← integral_complex_ofReal,← integral_complex_ofReal]
  unfold ratio
  simp_rw [hw,bare_eq A]
  rfl

lemma near_cut (hb : 0 < b) (hf : HasCompactSupport f)
    (h : Near P.L ε n (n+l) b m A.J.D.C A.J.D.C f z d)
    {cut : ℕ → ConformalQFT.Law} (hc : ∀ q, D.IsCut (dim ε) b m P.L n l q (cut q)) :
    ∀ᶠ q in atTop, ‖(Abstract.lap (cut q) f : ℂ) - z‖ ≤ d := by
  filter_upwards [(tendsto_add_atTop_nat 3).eventually h] with q hq
  obtain ⟨γ,hγ,he⟩ := hq
  rwa [← ratio_eq A hb hf (hc q) hγ]

lemma cut_bound (hb : 0 < b) (hf : HasCompactSupport f)
    (h : Near P.L ε n (n+l) b m A.J.D.C A.J.D.C f z d) (hz : ‖z‖ ≤ d)
    {cut : ℕ → ConformalQFT.Law} (hc : ∀ q, D.IsCut (dim ε) b m P.L n l q (cut q)) :
    ∀ᶠ q in atTop, Abstract.lap (cut q) f ≤ d+d := by
  filter_upwards [near_cut A hb hf h hc] with q hq
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  exact (norm_le_norm_sub_add _ z).trans (add_le_add hq hz)

omit [NeZero P.L] in
lemma cut_exp (hb : 0 < b) (h : D.IsCut (dim ε) b m P.L n l q ν) :
    Abstract.HasExp ν := by
  obtain ⟨γ,hγ⟩ := D.exists_gaussian (dim ε) P.odd.pos (n+l) q
  exact fun _ hf => (Volume.cut_laplace P.odd.pos hb h hγ hf).1

end Physical
end
end ConformalQFT.Lattice.Bridge
