import ConformalQFT.MeshDecomposition
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The exact twisted Gaussian law as successive independent sums.
The fluctuation matrices may be singular. All fields in this identity
are restricted to the original lattice sites. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix ConformalPhi4 Shell
open scoped Real FourierTransform SchwartzMap MatrixOrder
noncomputable section
set_option maxHeartbeats 1500000

abbrev Vector (N : ℕ) := EuclideanSpace ℝ (Box N)
def onBox (N : ℕ) (c : Site → ℝ) : Matrix (Box N) (Box N) ℝ :=
  .of fun x y => c (x.val-y.val)

def gaussian (N : ℕ) (c : Site → ℝ) : Measure (Vector N) :=
  multivariateGaussian 0 (onBox N c)

instance (N : ℕ) (c : Site → ℝ) : IsGaussian (gaussian N c) := by
  unfold gaussian
  infer_instance

lemma harmonic_pos (N : ℕ) (p : R3) : (onBox N (fun z => harmonic z p)).PosSemidef := by
  let a (x : Box N) := ∑ i, p i * (x.val i:ℝ)
  let u := Real.cos ∘ a
  let v := Real.sin ∘ a
  have he : onBox N (fun z => harmonic z p) = vecMulVec u (star u) + vecMulVec v (star v) := by
    ext x y
    simp only [onBox,of_apply,harmonic,Pi.sub_apply,Int.cast_sub,mul_sub,
      Finset.sum_sub_distrib,Real.cos_sub,Matrix.add_apply,vecMulVec,Pi.star_apply,star_trivial]
    rfl
  rw [he]
  exact (posSemidef_vecMulVec_self_star u).add (posSemidef_vecMulVec_self_star v)

lemma discrete_pos {N : ℕ} {f : R3 → ℝ} (hf : ∀ k ∈ cube (N/2), 0 ≤ f (momentum N k)) :
    (onBox N (discrete N f)).PosSemidef := by
  have he : onBox N (discrete N f) = ((N:ℝ)^3)⁻¹ •
      ∑ k ∈ cube (N/2), f (momentum N k) • onBox N (fun z => harmonic z (momentum N k)) := by
    ext x y
    simp only [onBox,of_apply,discrete,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
      div_eq_inv_mul]
  rw [he]
  exact (posSemidef_sum _ fun k hk => (harmonic_pos _ _).smul (hf k hk)).smul (by positivity)

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {s L : ℝ} {N k : ℕ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioo (3/4:ℝ) 1) (hL : 1 ≤ L) (hN : Odd N)

lemma bandIntegral_nonneg (F : ℝ → ℝ) (hs : s ∈ Ioo (3/4:ℝ) 1)
    {A : Set ℝ} (hA : A ⊆ Ioi 0) (p : R3) : 0 ≤ bandIntegral F s A p := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hA
    (le_refl (MeasureTheory.volume : Measure ℝ))) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      div_nonneg (band_nonneg hs' F r _) (le_of_lt hr)))

include hs hL in
lemma residual_pos (F : ℝ → ℝ) (N k : ℕ) :
    (onBox N (residual F s L N k)).PosSemidef :=
  discrete_pos fun _ _ => bandIntegral_nonneg F hs (Ioi_subset_Ioi (lower_nonneg hL k)) _

include hB hF hn hs hL hN in
lemma twistedStep_pos (hbox : L^(k+1) ≤ N) :
    (onBox N (twistedStep F s L N k)).PosSemidef := by
  have he : onBox N (twistedStep F s L N k) =
      (L^k)^(3-2*s) • onBox N
        (discrete N (bandIntegral F s (Ioc (lower L k) (L^(k+1))))) := by
    ext i j
    exact twistedStep_eq hB hF hn hs hL hN hbox _
  rw [he]
  have hp := zero_lt_one.trans_le hL
  exact (discrete_pos (fun _ _ => bandIntegral_nonneg F hs
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (lower_nonneg hL k))) _)).smul (by positivity)

private lemma gaussian_split {f g c : Site → ℝ} {a b : ℝ}
    (hf : (onBox N f).PosSemidef) (hg : (onBox N g).PosSemidef)
    (he : ∀ z, c z = a^2 * f z + b^2 * g z) :
    gaussian N c = ((gaussian N f).map (a • ·)) ∗ ((gaussian N g).map (b • ·)) := by
  have hm : onBox N c = a^2 • onBox N f + b^2 • onBox N g := by
    ext i j
    exact he _
  have hc := (hf.smul (sq_nonneg a)).add (hg.smul (sq_nonneg b))
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv,charFun_map_smul,charFun_map_smul]
  simp only [gaussian,hm,charFun_multivariateGaussian hc,charFun_multivariateGaussian hf,
    charFun_multivariateGaussian hg,inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,
    add_mulVec,dotProduct_add,smul_mulVec,WithLp.ofLp_smul,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.exp_add]
  congr 1
  ring

def scaleLaw (N : ℕ) (c : Site → ℝ) (H Δ : ℝ) :=
  (gaussian N c).map (H^(-Δ) • ·)

instance (N : ℕ) (c : Site → ℝ) (H Δ : ℝ) :
    IsProbabilityMeasure (scaleLaw N c H Δ) :=
  Measure.isProbabilityMeasure_map (measurable_const_smul _).aemeasurable

include hB hF hn hs hL hN in
theorem gaussian_step (hbox : L^(k+1) ≤ N) :
    gaussian N (residual F s L N k) =
      scaleLaw N (twistedStep F s L N k) (L^k) ((3-2*s)/2) ∗
        gaussian N (residual F s L N (k+1)) := by
  have hp := pow_pos (zero_lt_one.trans_le hL) k
  have h (z) : residual F s L N k z = ((L^k)^(-((3-2*s)/2)))^2 * twistedStep F s L N k z +
      (1:ℝ)^2 * residual F s L N (k+1) z := by
    rw [residual_step hB hF hn hs hL hN hbox,one_pow,one_mul,← Real.rpow_mul_natCast hp.le,
      show -((3-2*s)/2) * ((2:ℕ):ℝ) = -(3-2*s) by push_cast; ring]
  simpa [scaleLaw] using gaussian_split (twistedStep_pos hB hF hn hs hL hN hbox)
    (residual_pos hs hL F N (k+1)) h

include hn hs hN in
theorem gaussian_initial (L : ℝ) :
    gaussian N (residual F s L N 0) = multivariateGaussian 0 (operator N s)⁻¹ := by
  rw [operator_inverse hN,gaussian]
  congr 1
  ext i j
  exact residual_zero hn hs hN _ _

lemma lastCov_pos (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioc (3/4:ℝ) (4/5))
    {q H : ℕ} (hq : Odd q) (hH : Odd H) :
    (onBox (q*H) (lastCov F s q H)).PosSemidef := by
  obtain ⟨_,_,h⟩ := terminal_decay F hq 0
  have he : onBox (q*H) (lastCov F s q H) =
      ∑ i ∈ cube ((q*H)/2), terminal F s q H i •
        onBox (q*H) (fun z => harmonic z (momentum (q*H) i)) := by
    ext x y
    simp only [onBox,of_apply,lastCov,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  rw [he]
  exact posSemidef_sum _ fun i hi => (harmonic_pos _ _).smul (h _ hs _ hH i hi).1

lemma gaussian_last (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioc (3/4:ℝ) (4/5)) {l q : ℕ}
    (hl : Odd l) (hq : Odd q) {J : ℕ} (hJ : J ≠ 0) :
    gaussian (q*l^J) (residual F s l (q*l^J) J) =
      scaleLaw (q*l^J) (lastCov F s q (l^J)) ((l:ℝ)^J) ((3-2*s)/2) := by
  let a := ((l:ℝ)^J)^(-((3-2*s)/2))
  have hp : 0 < (l:ℝ)^J := pow_pos (by exact_mod_cast hl.pos) _
  have hm : onBox (q*l^J) (residual F s l (q*l^J) J) =
      a^2 • onBox (q*l^J) (lastCov F s q (l^J)) := by
    ext x y
    rw [Matrix.smul_apply,smul_eq_mul, onBox,of_apply,residual_last _ _ hl.pos _ _ hJ]
    unfold a
    rw [← Real.rpow_mul_natCast hp.le,show -((3-2*s)/2) * ((2:ℕ):ℝ) = -(3-2*s) by
      push_cast; ring]
    rfl
  have hi := lastCov_pos F hs hq (show Odd (l^J) from hl.pow)
  apply Measure.ext_of_charFun
  funext t
  rw [scaleLaw,charFun_map_smul]
  simp only [gaussian,hm,charFun_multivariateGaussian (hi.smul (sq_nonneg a)),
    charFun_multivariateGaussian hi,inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,
    smul_mulVec,WithLp.ofLp_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  unfold a
  rw [sq,mul_assoc]

/-- Successive independent fluctuations, with the field scaling applied
to each summand in the units of the initial lattice. -/
def assemble (F : ℝ → ℝ) (s L : ℝ) (N : ℕ) : ℕ → Measure (Vector N) → Measure (Vector N)
  | 0 => id
  | k+1 => fun μ => assemble F s L N k
    (scaleLaw N (twistedStep F s L N k) (L^k) ((3-2*s)/2) ∗ μ)

include hB hF hn hs hL hN in
theorem assemble_residual (hbox : L^k ≤ N) :
    assemble F s L N k (gaussian N (residual F s L N k)) =
      multivariateGaussian 0 (operator N s)⁻¹ := by
  induction k with
  | zero => exact gaussian_initial hn hs hN L
  | succ k ih =>
    simp only [assemble,← gaussian_step hB hF hn hs hL hN hbox]
    exact ih ((pow_le_pow_right₀ hL k.le_succ).trans hbox)

include hB hF hn in
theorem assemble_law (hs : s ∈ Ioc (3/4:ℝ) (4/5)) {l q : ℕ}
    (hl : Odd l) (hq : Odd q) {J : ℕ} (hJ : J ≠ 0) :
    let N := q*l^J
    assemble F s l N J (scaleLaw N (lastCov F s q (l^J)) ((l:ℝ)^J) ((3-2*s)/2)) =
      multivariateGaussian 0 (operator N s)⁻¹ := by
  intro N
  rw [← gaussian_last F hs hl hq hJ]
  exact assemble_residual hB hF hn ⟨hs.1,by linarith [hs.2]⟩
    (by exact_mod_cast hl.pos) (hq.mul hl.pow) (by exact_mod_cast Nat.le_mul_of_pos_left _ hq.pos)

end
end ConformalQFT.Lattice.Mesh
