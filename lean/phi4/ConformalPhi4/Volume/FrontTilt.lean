import ConformalPhi4.Volume.EarlyMark

/-! The source on the first n shells translates the terminal field and
produces the fine-band Gaussian gain. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {F G : Cylinder} {φ : Sm}

def sourced (A : D.Dynamics P ε) (n : ℕ) (f : Limit.Test) (F : Cylinder) : Cylinder :=
  fun a _ ψ => (Real.exp (smearSource (frontSource A n f) ψ):ℂ) * F a ψ

omit [NeZero P.L] in
lemma front_smear (A : D.Dynamics P ε) (n : ℕ) (hf : HasCompactSupport f) (φ ζ : Sm) :
    smearSource (frontSource A n f) (shrink A n φ + ζ) =
      smearSource (f ∘ euclid) φ + smearSource (frontSource A n f) ζ := by
  have hp := scale_pos A n
  have he : smearSource (frontSource A n f) (shrink A n φ) = smearSource (f ∘ euclid) φ := by
    rw [shrink,smear_coarse hp]
    refine congrArg (fun j => smearSource j φ) ?_
    funext x
    simp only [frontSource,bareSource,nextSource,inv_smul_smul₀ hp.ne',Real.inv_rpow hp.le,
      mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']
  rw [← he]
  let j := frontSource A n f
  let u := shrink A n φ
  change (∫ x, j x * ((u:E3 → ℝ) x + (ζ:E3 → ℝ) x)) = _
  simp_rw [mul_add]
  have hj := front_bc A n hf
  exact integral_add (hj.mul_cont (sm_cont u)).integrable (hj.mul_cont (sm_cont ζ)).integrable

def frontGain (A : D.Dynamics P ε) (n : ℕ) (f : Limit.Test) (γ : Measure Sm) : ℂ :=
  Real.exp (Var[smearSource (frontSource A n f);γ]/2)

omit [NeZero P.L] in
lemma frontGain_ne (A : D.Dynamics P ε) (n : ℕ) (f : Limit.Test) (γ : Measure Sm) :
    frontGain A n f γ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem Front.tilt [NeZero a] (hr : Front A g m n F G) (ha : 29 ≤ a)
    (hg : D.Gaussian (scalingDimension ε) P.L n (a-3) γ)
    (hf : HasCompactSupport f) (hs : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (hh : CompactPath H) (hp : φ ∈ periodicSet a)
    (hi : Integrable (fun ζ => sourced A n f F (sideAt P.L (a-3) n) (shrink A n φ + ζ)) γ) :
    (∫ ζ, sourced A n f F (sideAt P.L (a-3) n) (shrink A n φ + ζ) ∂γ) =
      (frontGain A n f γ * emptyVac A g m (a-3) 0 n) * dressed hh (f ∘ euclid) a (G a) φ := by
  let c := Complex.exp (smearSource (f ∘ euclid) φ : ℂ)
  let K := fun ζ => F (sideAt P.L (a-3) n) (shrink A n φ + ζ)
  have he (ζ) : sourced A n f F (sideAt P.L (a-3) n) (shrink A n φ + ζ) =
      c * ((Real.exp (smearSource (frontSource A n f) ζ):ℂ) * K ζ) := by
    rw [sourced,front_smear A n hf,Real.exp_add,Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc]
  simp_rw [he] at hi ⊢
  have ht := tilt_integral P.odd.pos hg (front_bc A n hf) (fine_cov A (by omega) hg hf hs hh)
    (F := K) ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)) _).mp hi)
  have he' (ζ) : K (ζ + shrink A n (wrap a hh)) =
      F (sideAt P.L (a-3) n) (shrink A n (φ + wrap a hh) + ζ) := by
    unfold K; rw [map_add,add_assoc,add_comm ζ]
  simp_rw [he'] at ht
  have hp' : φ + wrap a hh ∈ periodicSet a :=
    fun x z => congrArg₂ (· + ·) (hp x z) (wrap_periodic hh x z)
  rw [integral_const_mul,ht.2,hr.integral ha hp' hg ht.1,dressed,frontGain]
  unfold c; ring

end
end ConformalPhi4.Volume
