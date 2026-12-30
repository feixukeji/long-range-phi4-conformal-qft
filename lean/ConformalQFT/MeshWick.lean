import ConformalQFT.MeshPairs
import ConformalQFT.MeshFluctuation
import ConformalPhi4.BMS.QuadraticMoment

/-! Two-point Wick splitting at the mesh samples, including the diagonal.
Only the sampled field, not its smooth interpolation, is stationary. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
open BMS.Order.Interpolation.Moment
open scoped ContDiff SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000

def sampleNoise (H : ℕ) (z : Site) (ζ : Sm) := (ζ : E3 → ℝ) (point H z).ofLp

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))

theorem noise_linear (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) {L : ℕ}
    (hl : 1 ≤ (L:ℝ)) (k : ℕ) {ι : Type} [Fintype ι] (x : ι → Site) (a : ι → ℝ) :
    let P := noise hs hn he hl k
    let Y := fun ζ => ∑ i, a i * sampleNoise (L^k) (x i) ζ
    HasGaussianLaw Y P ∧ (∫ ζ, Y ζ ∂P) = 0 ∧
      (∫ ζ, (Y ζ)^2 ∂P) = ∑ i, ∑ j, a i * a j *
        Shell.fluctuation F s ((3-2*s)/2) L k (x i-x j) := by
  intro P Y
  have hG : IsGaussianProcess (fun i => sampleNoise (L^k) (x i)) P :=
    (noise_gaussian_values hs hn he hl k).comp_right (fun i => (point (L^k) (x i)).ofLp)
  have heval (i) := hG.hasGaussianLaw_eval i
  have hpair (i j) : (∫ ζ, sampleNoise (L^k) (x i) ζ * sampleNoise (L^k) (x j) ζ ∂P) =
      Shell.fluctuation F s ((3-2*s)/2) L k (x i-x j) := by
    simp only [sampleNoise,point,Nat.cast_pow]
    exact noise_cardinal hs hn he hl hc k _ _
  refine ⟨(hG.smul a).hasGaussianLaw_fun_sum,?_,?_⟩
  · unfold Y
    rw [integral_finsetSum _ fun i _ => (heval i).integrable.const_mul (a i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : (∫ ζ, sampleNoise (L^k) (x i) ζ ∂P) = 0 := by
      simpa only [P,sampleNoise,pa_zero] using noise_mean hs hn he hl k 0 (point (L^k) (x i)).ofLp
    rw [integral_const_mul,hz,mul_zero]
  · have hi (i j) : Integrable (fun ζ => a i * sampleNoise (L^k) (x i) ζ *
        (a j * sampleNoise (L^k) (x j) ζ)) P :=
      ((heval i).memLp_two.const_mul _).integrable_mul ((heval j).memLp_two.const_mul _)
    simp only [Y,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hpair,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)

theorem noise_pair (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) {L : ℕ}
    (hl : 1 ≤ (L:ℝ)) (k : ℕ) (x y : Site) (u v : ℝ) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := fun z => (L:ℝ)^(-(2*d))*Shell.covariance F s d L (k+1) z
    PairLaw (noise hs hn he hl k) (fun ζ => sampleNoise (L^k) x ζ + u)
      (fun ζ => sampleNoise (L^k) y ζ + v) u v (C 0) (C (x-y)) (D 0) (D (x-y)) := by
  intro d C D
  let P := noise hs hn he hl k
  let G := Shell.fluctuation F s d L k
  have split (z) : C z - G z = D z := by
    rw [sub_eq_iff_eq_add',show G z + D z = C z from by
      unfold D; rw [← neg_mul]
      exact (Shell.split ⟨he.1,by linarith [he.2]⟩ F.continuous.measurable hn d hl k z).symm]
  have single (z : Site) (a : ℝ) :
      BMS.Order.Interpolation.Moment.Moments P (fun ζ => sampleNoise (L^k) z ζ + a) a (C 0) (D 0) := by
    have hg : HasGaussianLaw (sampleNoise (L^k) z) P :=
      (noise_gaussian_values hs hn he hl k).hasGaussianLaw_eval _
    have h₀ : (∫ ζ, sampleNoise (L^k) z ζ ∂P) = 0 := by
      simpa only [P,sampleNoise,pa_zero] using noise_mean hs hn he hl k 0 (point (L^k) z).ofLp
    have hv : (∫ ζ, (sampleNoise (L^k) z ζ)^2 ∂P) = G 0 := by
      simpa only [P,G,d,sampleNoise,point,spacing,Nat.cast_pow,pow_two,sub_self] using
        noise_cardinal hs hn he hl hc k z z
    rw [← split]
    exact moments hg h₀ hv a (C 0)
  refine ⟨single x u,single y v,fun a b => ?_⟩
  have symm : G (y-x) = G (x-y) := by
    rw [← neg_sub]
    exact Shell.block_even ..
  obtain ⟨hg,h₀,hv⟩ := noise_linear hs hn he hc hl k ![x,y] ![a,b]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,sub_self] at hg h₀ hv
  have hm := moments hg h₀ hv (mix u v a b) (var (C 0) (C (x-y)) a b)
  convert hm using 1
  · funext ζ; unfold mix; ring
  · rw [← split,← split]
    unfold var
    unfold G at *
    rw [symm]
    ring

theorem wick_mean {P : Measure Sm} {f g : Sm → ℝ} {C D : Site → ℝ} {z : Site} {u v : ℝ}
    (hp : PairLaw P f g u v (C 0) (C z) (D 0) (D z)) (w : Kernels) :
    Integrable (fun ζ => wickPair w C z (f ζ) (g ζ)) P ∧
      (∫ ζ, wickPair w C z (f ζ) (g ζ) ∂P) = wickPair w D z u v := by
  have h₃ := hp.mean₆.int.ofReal.const_mul (8*w 0 z)
  have h₂ := hp.mean22.int.ofReal.const_mul (18*w 1 z)
  have h₁ := hp.mean11.int.ofReal.const_mul (24*w 2 z)
  refine ⟨(h₃.sub h₂).sub h₁,?_⟩
  unfold wickPair
  erw [integral_sub (h₃.sub h₂) h₁,integral_sub h₃ h₂]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,← hp.mean₆.eq,← hp.mean22.eq,
    ← hp.mean11.eq,← integral_complex_ofReal,← integral_complex_ofReal,← integral_complex_ofReal]
  rfl

lemma read_noise {H L i σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (hH : Odd H) (hp : IsPoly L i X)
    {z : Site} (hz : z ∈ region H X) (φ : BMS.Field σ hσ X) (ζ : Sm) :
    readSite H (restrictSmooth σ hσ X ζ + φ) z = sampleNoise H z ζ + readSite H φ z := by
  obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
  have h := point_in_cb hH x hz
  rw [readSite,readSite,QEstimate.inside hp ⟨x,hx⟩ h,QEstimate.inside hp ⟨x,hx⟩ h,
    trace_sum _ _ _ _ (cb_sub_cube h)]
  exact congrArg (· + _) (sampleValue_smooth hH ζ ⟨x,hx⟩ hz)

theorem meshQ_average (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) {L : ℕ} (ho : Odd L)
    (k i : ℕ) {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (g : ℂ) (w : Kernels)
    (φ : BMS.Field σ hσ X) :
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := fun z => (L:ℝ)^(-(2*d))*Shell.covariance F s d L (k+1) z
    let f := fun ζ => meshQ (L^k) L i g C w (restrictSmooth σ hσ X ζ + φ)
    Integrable f P ∧ (∫ ζ, f ζ ∂P) = meshQ (L^k) L i g D w φ := by
  classical
  intro P d C D f
  by_cases hp : IsPoly L i X
  · let H := L^k
    have hH : Odd H := ho.pow
    have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
    let term := fun z ζ => pairValue H w C (restrictSmooth σ hσ X ζ + φ) z
    have h (z) (hz : z ∈ pairs H i X) :
        Integrable (term z) P ∧ (∫ ζ, term z ζ ∂P) = pairValue H w D φ z := by
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      simp only [term,pairValue,read_noise hH hp hm.1,read_noise hH hp hm.2]
      exact wick_mean (C := C) (D := D) (z := z.1-z.2)
        (noise_pair hs hn he hc hl k z.1 z.2 (readSite H φ z.1) (readSite H φ z.2)) w
    simp only [f,meshQ,if_pos hp]
    refine ⟨((integrable_finsetSum _ fun z hz => (h z hz).1).const_mul _).div_const _,?_⟩
    rw [integral_div,integral_const_mul,integral_finsetSum _ fun z hz => (h z hz).1]
    exact congrArg (fun a => g^2 * a / (H:ℂ)^6)
      (Finset.sum_congr rfl fun z hz => (h z hz).2)
  · simp [f,meshQ,hp]

end
end ConformalQFT.Lattice.Mesh
