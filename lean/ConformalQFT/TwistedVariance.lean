import ConformalQFT.TwistedSource

/-! A uniform variance bound for finite signed sources in any twisted
shell. At a single point a one-block lift always suffices. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling
open Volume (InBox Lift reduce)
open Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {D : Finset Blk} {j : Sm → ℝ} {M : ℝ} {γ : Measure Sm}

lemma Atomic.gaussian (hj : Atomic D j M)
    (hg : IsGaussianProcess (fun x φ => DCutoff.eval φ x) γ)
    (hz : ∀ x, (∫ φ, DCutoff.eval φ x ∂γ) = 0) :
    HasGaussianLaw j γ ∧ (∫ φ, j φ ∂γ) = 0 := by
  obtain ⟨I,_,x,w,_,_,he⟩ := hj
  rw [funext he]
  refine ⟨((hg.comp_right x).smul w).hasGaussianLaw_fun_sum,?_⟩
  rw [integral_finsetSum _ fun i _ => (hg.hasGaussianLaw_eval (x i)).integrable.const_mul (w i)]
  exact sum_eq_zero fun i _ => by rw [integral_const_mul,hz,mul_zero]

lemma Atomic.variance_le (hj : Atomic D j M)
    (hg : IsGaussianProcess (fun x φ => DCutoff.eval φ x) γ)
    (hz : ∀ x, (∫ φ, DCutoff.eval φ x ∂γ) = 0)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x, (∫ φ, DCutoff.eval φ x ^ 2 ∂γ) ≤ C) :
    Var[j;γ] ≤ C * M^2 := by
  have hi (x : R3) := (hg.hasGaussianLaw_eval x).memLp_two
  have hb (x y : R3) : |∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ| ≤ C := by
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans (b := ∫ φ, (DCutoff.eval φ x ^ 2 + DCutoff.eval φ y ^ 2)/2 ∂γ) ?_ ?_
    · refine integral_mono ((hi x).integrable_mul (hi y)).abs
        (((hi x).integrable_sq.add (hi y).integrable_sq).div_const _) fun φ => ?_
      simp only [abs_le]
      constructor <;> nlinarith [sq_nonneg (DCutoff.eval φ x + DCutoff.eval φ y),
        sq_nonneg (DCutoff.eval φ x - DCutoff.eval φ y)]
    erw [integral_div,integral_add (hi x).integrable_sq (hi y).integrable_sq]
    linarith [h x,h y]
  obtain ⟨hg',hz'⟩ := hj.gaussian hg hz
  obtain ⟨I,_,x,w,_,hw,he⟩ := hj
  have hm (i l : I) : Integrable (fun φ => w i * DCutoff.eval φ (x i) *
      (w l * DCutoff.eval φ (x l))) γ :=
    ((hi _).const_mul _).integrable_mul ((hi _).const_mul _)
  refine le_trans (b := C * (∑ i, |w i|)^2) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hw _) hc)
  rw [variance_eq_integral hg'.aemeasurable,hz']
  simp only [sub_zero,he,pow_two,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hm i l]
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => hm i l]
  refine sum_le_sum fun l _ => ?_
  simp_rw [mul_mul_mul_comm (w i) _ (w l),integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)

variable {a L : ℕ} {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)

include hs hr hB hF hn in
theorem source_variance :
    ∃ C > (0:ℝ), ∀ s ∈ Set.Ioc (3/4:ℝ) (4/5), ∀ {L : ℕ} (ho : Odd L), 43 ≤ L →
      ∀ {a : ℕ} (ha : Odd a), 3 ≤ a → ∀ k : ℕ, ∀ {D j M}, Atomic D j M →
        Var[j;boxNoise hs F s ha ho k] ≤ C * M^2 := by
  obtain ⟨C,hC,H⟩ := jet_bound hs hr hB hF hn
  refine ⟨C,hC,?_⟩
  intro s he L ho hl a ha hb k D j M hj
  have hL : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  refine hj.variance_le (twisted_gaussian hs _ _ _) (twisted_mean hs _ _ _) hC.le ?_
  intro x
  let u := Volume.nearest ((L:ℝ)⁻¹ • x)
  have hu : InBox L u x := by
    intro i
    have h₀ := Volume.nearest_bound ((L:ℝ)⁻¹ • x) i
    have h₁ : x i = (L:ℝ) * (((L:ℝ)⁻¹ • x : R3) i) := (mul_inv_cancel_left₀ hL.ne' _).symm
    rw [h₁,← mul_sub,abs_mul,abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left h₀ hL.le).trans_eq (by ring)
  have hlift : Lift {reduce a u} (fun _ => u) :=
    ⟨fun _ hi => (mem_singleton.mp hi).symm,fun _ _ _ _ _ => ConformalPhi4.Lattice.touch_refl _⟩
  have hx : x ∈ Volume.liftedRegion L {reduce a u} (fun _ => u) :=
    ⟨_,mem_singleton_self _,hu⟩
  simp only [pow_two]
  refine le_trans (box_lift ha ho hs hB hF hn he hl hb k hlift hx hx).le ?_
  refine (le_abs_self _).trans ?_
  have h := (H s he L hL' k 0 (zeroIndex 10).property).2.1 x.ofLp x.ofLp
  have hz (f : R3 → ℝ) (t : R3) : diff _ (axes 0) f t = f t := rfl
  simpa only [jetCov,partialCov,mixed,hz] using! h

lemma Atomic.shell_gaussian (hj : Atomic D j M) (S : System) (k : ℕ) (ha : Odd a) :
    HasGaussianLaw j (shell hs S k ha) ∧ (∫ φ, j φ ∂shell hs S k ha) = 0 :=
  hj.gaussian (twisted_gaussian hs _ _ _) (twisted_mean hs _ _ _)

end
end ConformalQFT.Lattice.Mesh.Quotient
