import ConformalPhi4.Limit.PeriodRoute

/-! 带任意末层周期背景的两段分解。归一化约掉相同背景上的无源真空。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open BMS.FluctuationLaw (smearSource)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B : Finset Blk}
  {f : Test} {φ H : Sm} {q n m : ℕ} {γ : Measure Sm}

omit [NeZero P.L] in
lemma shrink_add (A : D.Dynamics P ε) (n m : ℕ) (φ : Sm) :
    shrink A (n+m) φ = shrink A n (shrink A m φ) := by
  induction n with
  | zero => rw [Nat.zero_add,shrink_zero]
  | succ n ih => rw [Nat.succ_add,shrink_succ,shrink_succ,ih]

omit [NeZero P.L] in
lemma moved_weight_int (_hc : A.Critical g μ) (hg : 0 < g)
    (law : D.Gaussian (scalingDimension ε) P.L (n+m) q γ) (hf : HasCompactSupport f) (u : Sm) :
    Integrable (fun ζ => weightAt D (scalingDimension ε) g μ P.L n m f q (u+ζ)) γ := by
  have := law.1
  obtain ⟨C,_,hC⟩ := gaussian_GF P.odd.pos (dim_lower A) law
  have hi := moved_integrable hC (front_bc A n hf) (cellWeight_bc (side_positive P.odd.pos (n+m) q))
    (cellWeight_nonneg _) hg μ (D.P (scalingDimension ε) 0 1 0) u 1
  simpa only [one_smul,add_comm _ u,Gf_cell,weightAt,frontSource] using hi

def shiftedIntegral (A : D.Dynamics P ε) (g μ : ℝ) (n m q : ℕ) (γ : Measure Sm)
    (f : Test) (φ : Sm) :=
  ∫ ζ, weightAt D (scalingDimension ε) g μ P.L n m f q (shrink A (n+m) φ + ζ) ∂γ

def atSeed (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ)
    (B : Finset Blk) {H : Sm} (hh : CompactPath H) :=
  shifted hh (unitSeed A g μ n B)

lemma shifted_bulk (A : D.Dynamics P ε) (g μ : ℝ) (n m q : ℕ) (f : Test) (u : Sm) :
    (weightAt D (scalingDimension ε) g μ P.L n m f q u : ℂ) =
      sourced A n f (bulkF A g μ 0) (wide P.L q n m) u := by
  rw [sourced,bulkF_zero,show (wide P.L q n m:ℝ) = _ from sideAt_fine P.odd.pos q n m,
    weightAt,gibbs,Real.exp_add,Complex.ofReal_mul,mul_comm]
  rfl

set_option maxHeartbeats 750000 in
theorem shifted_band (room : MarkRoom A) (he : P.A*ε ≤ P.cL)
    (hc : A.Critical g μ) (hg : 0 < g)
    (hq : 29 ≤ q+3) (law : D.Gaussian (scalingDimension ε) P.L (n+m) q γ)
    {ν : Measure Sm} (hv : D.Gaussian (scalingDimension ε) P.L n (sideAt P.L q m-3) ν)
    (hf : HasCompactSupport f) (hs : IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (hh : Confined B H) (hp : φ ∈ periodicSet ↑(q+3:ℕ)) :
    let j := (f ∘ euclid)
    let a := sideAt P.L q m
    (shiftedIntegral A g μ n m q γ f φ : ℂ) / (shiftedIntegral A g μ n m q γ 0 φ : ℂ) =
      frontGain A n f ν *
        (Volume.run A q m (fun ζ => density₁ a A g μ n j (atSeed A g μ n B hh.compact a)
           (shrink A m φ + ζ)) / Volume.run A q m (early A q m (bulkF A g μ n) φ)) := by
  intro j a
  obtain ⟨η,hη⟩ := D.exists_gaussian (scalingDimension ε) P.odd.pos m q
  let z := emptyVac A g μ (a-3) 0 n
  have hz : z ≠ 0 := emptyVac_ne _ _ _ _ _ _
  have ha := hq.trans (sideAt_ge P.odd.pos q m)
  let F : Cylinder := fun p _ ζ => sourced A n f (bulkF A g μ 0) p (shrink A (n+m) φ + ζ)
  let V : Cylinder := fun p _ ζ => bulkF A g μ 0 p (shrink A (n+m) φ + ζ)
  let G : Cylinder := fun p _ ζ => density₁ p A g μ n j (atSeed A g μ n B hh.compact p)
    (shrink A m φ + ζ)
  let U : Cylinder := fun p _ ζ => bulkF A g μ n p (shrink A m φ + ζ)
  have hF (ζ) : F (wide P.L q n m) ζ =
      (weightAt D (scalingDimension ε) g μ P.L n m f q (shrink A (n+m) φ + ζ) : ℂ) :=
    (shifted_bulk A g μ n m q f _).symm
  have hV (ζ) : V (wide P.L q n m) ζ =
      (weightAt D (scalingDimension ε) g μ P.L n m 0 q (shrink A (n+m) φ + ζ) : ℂ) := by
    rw [weightAt_zero]
    unfold V; rw [bulkF_zero,show (wide P.L q n m:ℝ) = _ from sideAt_fine P.odd.pos q n m]
  have hi : Integrable (F (wide P.L q n m)) γ :=
    (moved_weight_int hc hg law hf _).ofReal.congr (ae_of_all _ fun ζ => (hF ζ).symm)
  have hi' : Integrable (V (wide P.L q n m)) γ :=
    (moved_weight_int (f := 0) hc hg law HasCompactSupport.zero _).ofReal.congr
      (ae_of_all _ fun ζ => (hV ζ).symm)
  have hφ (θ) (hθ : θ ∈ periodicSet a) : shrink A m φ + θ ∈ periodicSet a :=
    fun x y => congrArg₂ (· + ·) (shrink_period A hp m x y) (hθ x y)
  have e (θ ζ : Sm) : shrink A (n+m) φ + (shrink A n θ + ζ) =
      shrink A n (shrink A m φ+θ) + ζ := by rw [shrink_add,map_add,add_assoc]
  have hn := two_band A law hη hv (F := F) (G := G) (mul_ne_zero (frontGain_ne A n f ν) hz)
    hi (fun θ hθ hint => by
      simp only [F,e] at hint ⊢
      exact ((front_bulk room he hc n).tilt ha hv hf hs hh.compact (hφ θ hθ) hint).trans
        (congrArg (_ * ·) (split_single A g μ n hh _ j)))
  have hd := two_band A law hη hv (F := V) (G := U) hz hi' (fun θ hθ hint => by
    simp only [V,e] at hint ⊢
    exact (front_bulk room he hc n).integral ha (hφ θ hθ) hv hint)
  unfold shiftedIntegral
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← funext hF,← funext hV]
  unfold wide
  erw [hn,hd]
  rw [mul_comm _ z,mul_assoc,mul_div_mul_left _ _ hz,mul_div_assoc]
  rfl

end
end ConformalPhi4.Limit
