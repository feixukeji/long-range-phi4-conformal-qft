import ConformalQFT.MeshBorn
import ConformalQFT.MeshStep
import ConformalPhi4.BMS.QuadraticAlgebra

/-! At any fixed mesh the polynomial terms in the interpolated
activity have moments of every order. No norm estimate on the kernel
is required for this finite-dimensional assertion. -/
namespace ConformalQFT.Lattice.Mesh.Step
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1250000

variable {P : Measure Sm} [IsProbabilityMeasure P] {f u : Sm → ℝ}

omit [IsProbabilityMeasure P] in
private lemma rich_cast (h : Rich P f) : Rich P (fun ζ => (f ζ:ℂ)) :=
  h.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable h.meas) (by simp)

lemma rich_wick (hf : Rich P f) (hu : Rich P u) (w : Kernels) (C : Site → ℝ) (z : Site) :
    Rich P (fun ζ => wickPair w C z (f ζ) (u ζ)) := by
  have h₃ : Rich P (fun ζ => W33 (f ζ) (u ζ) (C 0) (C z)) := by
    unfold W33
    repeat' first | exact hf | exact hu | apply Rich.const | apply Rich.pow | apply Rich.mul | apply Rich.sub | apply Rich.add
  have h₂ : Rich P (fun ζ => W22 (f ζ) (u ζ) (C 0) (C z)) := by
    unfold W22
    repeat' first | exact hf | exact hu | apply Rich.const | apply Rich.pow | apply Rich.mul | apply Rich.sub | apply Rich.add
  have h₁ : Rich P (fun ζ => W11 (f ζ) (u ζ) (C 0) (C z)) := by
    unfold W11
    repeat' first | exact hf | exact hu | apply Rich.const | apply Rich.pow | apply Rich.mul | apply Rich.sub | apply Rich.add
  exact (((Rich.const _).mul (rich_cast h₃)).sub
    ((Rich.const _).mul (rich_cast h₂))).sub ((Rich.const _).mul (rich_cast h₁))

lemma rich_sum {ι : Type} (E : Finset ι) (f : ι → Sm → ℂ) (h : ∀ i ∈ E, Rich P (f i)) :
    Rich P (fun ζ => ∑ i ∈ E, f i ζ) := by
  induction E using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Rich.const _
  | @insert i E hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))
    {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}

theorem rich_meshQ (ho : Odd L) (k : ℕ) (g : ℂ) (C : Site → ℝ) (w : Kernels)
    (φ : BMS.Field σ hσ X) :
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Rich P (fun ζ => meshQ (L^k) L 0 g C w (restrictSmooth σ hσ X ζ + φ)) := by
  intro P
  by_cases hp : IsPoly L 0 X
  · let H := L^k
    have hH : Odd H := ho.pow
    have hG := noise_gaussian_values hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    have hv (x) (hx : x ∈ region H X) :
        Rich P (fun ζ => readSite H (restrictSmooth σ hσ X ζ + φ) x) := by
      simp_rw [read_noise hH hp hx]
      have hg : ProbabilityTheory.HasGaussianLaw (sampleNoise H x) P :=
        hG.hasGaussianLaw_eval _
      have hr : Rich P (sampleNoise H x) := ⟨hg.integrable.aestronglyMeasurable,
        fun _ => MemLp.integrable_norm_pow' (hg.memLp (by finiteness))⟩
      exact hr.add (Rich.const _)
    let term := fun z ζ => pairValue H w C (restrictSmooth σ hσ X ζ + φ) z
    have hpairs (z) (hz : z ∈ pairs H 0 X) : Rich P (term z) := by
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      exact rich_wick (hv _ hm.1) (hv _ hm.2) w C _
    simp only [meshQ,if_pos hp,div_eq_mul_inv]
    exact ((Rich.const _).mul (rich_sum _ term hpairs)).mul (Rich.const _)
  · simp only [meshQ,if_neg hp]
    exact Rich.const _

def previous (H : ℕ) (ho : Odd L) (d : ℝ) (g : ℂ) (D : Site → ℝ) (w : Kernels)
    (φ : BMS.Field σ hσ Z) (X : Finset Blk) :=
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
    meshQ H L 0 g (fun z => (L:ℝ)^(-(2*d))*D z) w (shrinkField ho d hu φ)
  else 0

def secondK (H : ℕ) (ho : Odd L) (d : ℝ) (C : Site → ℝ) (ct : ℝ) (u : Input σ hσ)
    (φ : BMS.Field σ hσ Z) (X : Finset Blk) (ζ : Sm) :=
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
    let ψ := shrinkField ho d hu φ
    meshQ H L 0 u.g C u.w (restrictSmooth σ hσ X ζ + ψ) *
      Complex.exp (-meshPotential H ∅ u.g u.m ct ψ)
  else 0

end
end ConformalQFT.Lattice.Mesh.Step
