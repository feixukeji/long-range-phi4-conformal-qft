import ConformalPhi4.Volume.Unit
import ConformalPhi4.Volume.Support

/-! Removal of the common vacuum before taking any limits. At depth one
the remaining field is exactly zero. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS BMS.FluctuationLaw Extraction Polymer Ins Classical

variable {a L : ℕ} [NeZero a] [NeZero L] {D : DCutoff} {Δ g m : ℝ}
  {γ : Measure Sm} {j : E3 → ℝ}

def ratio (v : Site a → ℂ) (K : Pol a ℂ) (X : Finset (Site a)) : ℂ :=
  gOut Adj univ v K X / Z v K

theorem marked_ratio (v : Site a → ℂ) (K k : Pol a ℂ) :
    Marked v K k / Z v K = ∑ X, k X * ratio v K X := by
  rw [Marked,insertOne,Finset.sum_div]
  simp only [ratio,mul_div_assoc,powerset_univ]

theorem pair_ratio (v : Site a → ℂ) (K k l : Pol a ℂ) :
    Pair v K k l / Z v K =
      ∑ Y, l Y * ∑ X ∈ univ.filter (Apart Adj Y), k X * ratio v K (Y ∪ X) := by
  simp only [Pair,insertTwo,powerset_univ,Finset.sum_div,mul_div_assoc,ratio]
  congr!

theorem pair_step_ratio (ha : 3 ≤ a) (hL : 1 < L) (law : ShellLaw D Δ a L γ)
    {s : Slice a L} (hp : ∀ i : Site (a*L), s.p i ∈ localRing L {parent a L i})
    {K k l : Pol (a*L) (Sm → ℂ)} {x y : Site (a*L)} (h : s.Admissible γ K)
    (hk : At x k) (hl : At y l) (h₁ : s.Admissible γ (K+k)) (h₂ : s.Admissible γ (K+l))
    (h₃ : s.Admissible γ (K+k+l)) :
    let H := s.output γ K
    let R := ratio s.coarse H
    (∫ ζ, Pair s.fine K k l ζ ∂γ) / (∫ ζ, Z s.fine K ζ ∂γ) =
      (∑ Y, s.linear γ K l Y *
        ∑ X ∈ univ.filter (Apart Adj Y), s.linear γ K k X * R (Y ∪ X)) +
      ∑ X, s.joint γ K k l X * R X := by
  intro H R
  rw [s.step_pair ha hL law hp h hk hl h₁ h₂ h₃,s.step ha hL law hp h,
    mul_div_mul_left _ _ s.total_ne,add_div,pair_ratio,marked_ratio]

omit [NeZero a] [NeZero L] in
theorem bare_partition_ne [IsProbabilityMeasure γ] (D : DCutoff) (hg : 0 < g)
    (Δ m t : ℝ) : (∫ ζ, (Real.exp (-D.V Δ g m t ζ) : ℂ) ∂γ) ≠ 0 := by
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr (integral_exp_pos (D.integrable_density hg Δ m t)).ne'

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

local instance (priority := high) ratioEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem first_ratio (A : D.Dynamics P ε) (ha : 3 ≤ a) (hg : 0 < g)
    (law : ShellLaw D (scalingDimension ε) a P.L γ) (m : ℝ)
    (F₀ F₁ : Finset (Site a) → Site a → ℂ)
    {B : Finset (Site (a*P.L))} (hb : B.Nonempty) (hj : Ward1.BC j)
    {f : Site a → Grid} (hl : Lift (B.image (parent a P.L)) f)
    (hs : Inside j (liftedRegion P.L (B.image (parent a P.L)) f)) :
    letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
    let d := scalingDimension ε
    let s := Slice.initial a P.L D d g m 0 F₀ F₁
    let H := s.output γ 0
    let w := fun X => normalized γ j * bareUnit s.fine B X
    let t : ℝ := ↑(a*P.L)
    let b := ∫ x, j x * ∫ y, j y * D.P d (P.L:ℝ)⁻¹ 1 (DCutoff.euclid (x-y))
    let u := fun ζ => (Real.exp (-D.V d g m t ζ) : ℂ)
    Z s.coarse H ≠ 0 ∧
      (∫ ζ, Complex.exp (smearSource j ζ : ℂ) * u ζ ∂γ) / (∫ ζ, u ζ ∂γ) =
        Complex.exp ((b:ℂ)/2) * ∑ X, s.linear γ 0 w X * ratio s.coarse H X := by
  have : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have := law.1
  intro d s H w t b u
  have hp : 1 < P.L := by exact_mod_cast P.L1
  have he : (∫ ζ, u ζ ∂γ) = s.total * Z s.coarse H := by
    simpa only [zero_add] using Slice.first_step ha hp P.odd hg law m 0 F₀ F₁
  have hn : Z s.coarse H ≠ 0 :=
    right_ne_zero_of_mul (he ▸ (bare_partition_ne (γ := γ) D hg d m t : (∫ ζ, u ζ ∂γ) ≠ 0))
  refine ⟨hn,?_⟩
  have h₁ := first_source A ha hg law m 0 F₀ F₁ hb hj hl hs
  have hz (ζ : Sm) : blend P.L 1 d (0,ζ) = ζ := by simp [blend]
  have hjz : smearSource (nextSource P.L d j) 0 = 0 := by simp [smearSource]
  have hv : Var[smearSource j;γ] = b := periodic_variance A ha law hl hj hs
  have h₂ : (∫ ζ, Complex.exp (smearSource j ζ : ℂ) * u ζ ∂γ) =
      Complex.exp ((b:ℂ)/2) * s.total * Marked s.coarse H (s.linear γ 0 w) := by
    change (∫ ζ, Complex.exp (smearSource j (blend P.L 1 d (0,ζ)) : ℂ) *
      u (blend P.L 1 d (0,ζ)) ∂γ) = Complex.exp (smearSource (nextSource P.L d j) 0 : ℂ) *
      Complex.exp ((Var[smearSource j;γ] : ℂ)/2) *
      (Slice.initial a P.L D d g m (scl ((P.L:ℝ)^(-d)) (P.L:ℝ)⁻¹ 0) F₀ F₁).total *
      Marked _ _ _ at h₁
    simp only [hz,hjz,Complex.ofReal_zero,Complex.exp_zero,one_mul,map_zero,hv] at h₁
    exact h₁
  rw [h₂,he,← marked_ratio,mul_assoc, mul_div_assoc,mul_div_mul_left _ _ s.total_ne]

end
end ConformalPhi4.Volume
