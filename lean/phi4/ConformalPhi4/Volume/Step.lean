import ConformalPhi4.Volume.Shell
import ConformalPhi4.Volume.Off

/-! Exact torus integration at fixed external coarse field. The inputs v and p
are the uncovered tilde weight and the difference from it. The vacuum is part
of the same fixed extraction at all corners. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Reblock Ins Classical

abbrev Pol (a : ℕ) (R : Type) := Finset (Site a) → R

variable {a L : ℕ} [NeZero a] [NeZero L] {R : Type} [CommRing R]

def Z (v : Site a → R) (K : Pol a R) := gasOn Adj univ v K
def Marked (v : Site a → R) (K k : Pol a R) := insertOne Adj univ v K k
def Pair (v : Site a → R) (K k k' : Pol a R) := insertTwo Adj univ v K k k'

theorem unit (v : Site a → R) (K : Pol a R) (B : Finset (Site a)) :
    Marked v K (unitA Adj univ v K B) = Z v K :=
  (gas_unit adj_refl (fun _ _ => adj_symm) (subset_univ B) v K).symm

theorem enlarge (v : Site a → R) (K k : Pol a R) (B : Finset (Site a)) :
    Marked v K (mergeAt Adj univ B v K k) = Marked v K k :=
  mergeAt_eq adj_refl (fun _ _ => adj_symm) (subset_univ B) _ _ _

theorem pair_zero (v : Site a → R) (K : Pol a R) {k k' : Pol a R} {x y : Site a}
    (hx : At x k) (hy : At y k') (h : Adj x y) : Pair v K k k' = 0 :=
  pair_touch _ _ _ hx hy (adj_symm h)

def small (a : ℕ) [NeZero a] : Finset (Finset (Site a)) :=
  univ.powerset.filter fun W => Conn Adj W ∧ W.card ≤ 8

/-- Data evaluated at the external field. v is deterministic. p still depends
on the noise. F₀ is the scalar part and F₁ the rest of the block extraction. -/
structure Slice (a L : ℕ) where
  v : Site (a*L) → ℂ
  p : Site (a*L) → Sm → ℂ
  F₀ : Finset (Site a) → Site a → ℂ
  F₁ : Finset (Site a) → Site a → ℂ

namespace Slice
local instance (priority := high) siteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 800000
variable (s : Slice a L) (γ : Measure Sm)
local notation "π" => parent a L
local notation "W" => (Sm → ℂ)

def fine (i : Site (a*L)) := Pi.constRingHom Sm ℂ (s.v i) + s.p i
def grouped (i : Site a) := Extraction.wt s.v (univ.filter fun x => π x = i)
def factor (X : Finset (Site a)) (i : Site a) := Complex.exp (s.F₀ X i + s.F₁ X i)
def vac (i : Site a) := ∏ X ∈ (small a).filter (fun X => i ∈ X), Complex.exp (s.F₀ X i)
def total := ∏ i, s.vac i
def coarse (i : Site a) := (s.vac i)⁻¹ * newW s.grouped s.factor (small a) i

def integrated (K : Pol (a*L) W) : Pol a ℂ :=
  𝒮 π Adj Adj univ (fun H : Sm → ℂ => ∫ φ, H φ ∂γ) s.v K s.p

def output (K : Pol (a*L) W) : Pol a ℂ := fun X =>
  (∏ i ∈ X, s.vac i)⁻¹ * extr Adj univ s.grouped (s.integrated γ K) s.factor
    (fun Y i => (s.factor Y i)⁻¹) (small a) X

def linear (K k : Pol (a*L) W) : Pol a ℂ := s.output γ (K+k) - s.output γ K

def joint (K k l : Pol (a*L) W) : Pol a ℂ :=
  s.output γ (K+k+l) - s.output γ (K+k) - s.output γ (K+l) + s.output γ K

/-- Integrability is needed only on compatible products. -/
def Admissible (K : Pol (a*L) W) : Prop :=
  (∀ X, K X ∈ localRing L (X.image π)) ∧
  ∀ A ∈ fams Adj (univ : Finset (Site (a*L))), ∀ U' ⊆ univ \ U A,
    Integrable ((∏ X ∈ A, K X) * ∏ i ∈ U', s.p i) γ

omit [NeZero L] in
lemma vac_ne (i : Site a) : s.vac i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _

omit [NeZero L] in
lemma total_ne : s.total ≠ 0 := prod_ne_zero_iff.mpr fun i _ => s.vac_ne i

variable {s γ} {K H k l : Pol (a*L) W} {x y : Site (a*L)}

theorem output_off (h : At x (H-K)) : At (π x) (s.output γ H - s.output γ K) := by
  intro X hx
  rw [Pi.sub_apply,sub_eq_zero,output,output]
  exact congrArg (_ * ·) (extr_off (integrated_off (q := π) h) hx)

theorem linear_at (s : Slice a L) (γ : Measure Sm) (K : Pol (a*L) W) (h : At x k) :
    At (π x) (s.linear γ K k) :=
  output_off (by rwa [add_sub_cancel_left] : At x (K+k-K))

theorem joint_at (s : Slice a L) (γ : Measure Sm) (K : Pol (a*L) W)
    (hk : At x k) (hl : At y l) : At (π x) (s.joint γ K k l) ∧ At (π y) (s.joint γ K k l) := by
  constructor
  · intro X hx
    have h₁ := sub_eq_zero.mp (s.linear_at γ (K+l) hk X hx)
    have h₂ := sub_eq_zero.mp (s.linear_at γ K hk X hx)
    rw [add_right_comm] at h₁
    simp only [joint,Pi.add_apply,Pi.sub_apply,h₁,h₂]
    ring
  · intro X hy
    have h₁ := sub_eq_zero.mp (s.linear_at γ (K+k) hl X hy)
    have h₂ := sub_eq_zero.mp (s.linear_at γ K hl X hy)
    simp only [joint,Pi.add_apply,Pi.sub_apply,h₁,h₂]
    ring

variable {D : DCutoff} {Δ : ℝ} (ha : 3 ≤ a) (hL : 1 < L)
  (law : ShellLaw D Δ a L γ) (hp : ∀ i : Site (a*L), s.p i ∈ localRing L {parent a L i})
include ha hL law

lemma Admissible.integral (h : s.Admissible γ K) : Integrable (Z s.fine K) γ := by
  have E := shell_fluct ha (le_of_lt hL) law
  unfold Z gasOn
  refine E.int_sum _ _ fun A hA => ?_
  simp only [fine,prod_add,sum_mul]
  refine E.int_sum _ _ fun U' _ => ?_
  rw [mul_assoc,mul_comm (∏ i ∈ _ \ U', s.p i),← map_prod]
  exact E.int_const _ (h.2 _ hA _ Finset.sdiff_subset)

include hp

/-- B9, B11 and the vacuum normalization for the actual periodic shell law. -/
theorem step (h : s.Admissible γ K) :
    (∫ φ, Z s.fine K φ ∂γ) = s.total * Z s.coarse (s.output γ K) := by
  have hu : (univ : Finset (Site (a*L))).image π = univ :=
    image_univ_of_surjective parent_surjective
  have e := rg_step (q := π) (T := Adj) (T' := Adj) adj_refl (fun _ _ => adj_symm)
    (fun _ _ => adj_symm) (fun _ _ => parent_adj hL) (shell_fluct ha hL.le law)
    s.v h.1 hp univ h.2 (f := s.factor) (fi := fun X i => (s.factor X i)⁻¹)
    (fun X i => mul_inv_cancel₀ (Complex.exp_ne_zero _)) (S := small a)
    (fun _ hX => (mem_filter.mp hX).2.1.1) (fun X _ => by erw [hu]; exact subset_univ X)
  erw [hu] at e
  exact e.trans (gas_vacuum adj_refl _ _ s.vac s.vac_ne _)

/-- (3.1) for one torus mark, as an equality of actual integrals. -/
theorem step_marked (h : s.Admissible γ K) (h' : s.Admissible γ (K+k)) (hk : At x k) :
    (∫ φ, Marked s.fine K k φ ∂γ) =
      s.total * Marked s.coarse (s.output γ K) (s.linear γ K k) := by
  have he : Marked s.fine K k = Z s.fine (K+k) - Z s.fine K := by
    rw [Z,Z,gas_add adj_refl (fun _ _ => adj_symm) _ _ _ hk,add_sub_cancel_left]; rfl
  rw [he,Pi.sub_def,integral_sub (h'.integral ha hL law) (h.integral ha hL law),
    step ha hL law hp h',step ha hL law hp h,← mul_sub]
  exact congrArg (s.total * ·) (gas_sub adj_refl (fun _ _ => adj_symm) _ _ (s.linear_at γ K hk))

end Slice
end
end ConformalPhi4.Volume
