import ConformalQFT.TwistedResponse
import ConformalPhi4.Volume.MarkStep

/-! Cubic moments of the joint regulator on the occupied fine sites.
The factor nine after integration is admissible already at `L ≥ 180`
by the bound on `L^ε` in the mesh domain. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Mode reg lower upper rep reduce_rep children down)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600

variable {a L : ℕ} {κ ε : ℝ}

lemma nine_factor (hl : 180 ≤ L) (hle : (L:ℝ)^ε ≤ 2) :
    9 * (L:ℝ)^(1-2*scalingDimension ε) ≤ 1 := by
  have hL : (180:ℝ) ≤ L := by exact_mod_cast hl
  have hp : (0:ℝ) < L := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,
    show (1-2*scalingDimension ε)*((2:ℕ):ℝ) = ε-1 by unfold scalingDimension; push_cast; ring,
    Real.rpow_sub_one hp.ne',← mul_div_assoc,div_le_iff₀ hp]
  linarith

def jr (L : ℕ) (ε κ : ℝ) (Y : Finset (Volume.Site (a*L))) (φ ζ : Sm) :=
  joint L κ (fluctuationStrength L ε κ) Y (down L ε φ) ζ

lemma jr_pos (L : ℕ) (ε κ : ℝ) (Y : Finset (Volume.Site (a*L))) (φ ζ : Sm) :
    0 < jr L ε κ Y φ ζ := joint_pos ..

lemma jr_pow (L : ℕ) (ε κ : ℝ) (Y : Finset (Volume.Site (a*L))) (φ ζ : Sm) (n : ℕ) :
    jr L ε κ Y φ ζ ^ n = jr L ε (n*κ) Y φ ζ := by
  simp only [jr,joint,← prod_pow,Mode.reg,Volume.Freg,Volume.G,mul_pow,← Real.exp_nat_mul,
    fluctuationStrength,mul_assoc]

variable [NeZero a] [NeZero L] {X : Finset (Volume.Site a)}
  {Y : Finset (Volume.Site (a*L))}

lemma nine_scale (ho : Odd L) (hl : 180 ≤ L) (hle : (L:ℝ)^ε ≤ 2)
    (hk : 0 < κ) (hy : Y ⊆ children L X) (φ : Sm) :
    (∏ x ∈ Y, Volume.G 6 (9*κ) (down L ε φ) (lower L rep x)) ≤ reg κ X φ := by
  let W := Y.image (lower L (rep (a := a)))
  let Z := X.image (upper rep)
  have hw : ∀ y ∈ W, y.lev = 0 := by
    intro y hm; obtain ⟨i,_,rfl⟩ := mem_image.mp hm; rfl
  have hz : ∀ y ∈ Z, y.lev = 1 := Volume.upper_level _ _
  have hs : ∀ y ∈ W, up (L := L) y ∈ Z := by
    intro y hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [Volume.up_lower]
    exact mem_image_of_mem _ (Volume.mem_child_chart.mp (hy hi))
  let v := restrictSmooth 6 (by decide) Z φ
  have hu := (gradientEnergy_shrink ho (by decide : 2 ≤ 6) hs hw hz (scalingDimension ε) v).trans
    (mul_le_mul_of_nonneg_left (energy_subset v _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have h : largeReg (9*κ) (shrinkField ho (scalingDimension ε) hs v) ≤ largeReg κ v := by
    unfold largeReg
    rw [Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 9*κ)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (nine_factor hl hle)
      (mul_nonneg hk.le (GaussianSquare.grad_nonneg v))]
  unfold v at h
  rw [shrinkField_restrictSmooth,largeReg_restrictSmooth,largeReg_restrictSmooth,
    prod_image (Volume.lower_inj reduce_rep).injOn,prod_image (Volume.upper_inj reduce_rep).injOn] at h
  exact h

theorem cube_integral {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ha : Odd a) (ho : Odd L) (hl : 180 ≤ L)
    (hle : (L:ℝ)^ε ≤ 2) (hsize : 3 ≤ a) (k : ℕ) (hk : 27*(3*κ) ∈ Set.Ioc 0
      (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose)
    (hy : Y ⊆ children L X) (φ : Sm) :
    let γ := boxNoise hs F (power ε) ha ho k
    Integrable (fun ζ => jr L ε κ Y φ ζ ^ 3) γ ∧
      (∫ ζ, jr L ε κ Y φ ζ ^ 3 ∂γ) ≤ 2^Y.card * reg κ X φ := by
  have hp : 0 < κ := by linarith [hk.1]
  have h := box_regulator hs hr hB hF hn he ha ho (by omega) hsize k hk
    ⟨by positivity,le_rfl⟩ .joint (down L ε φ) Y
  simp only [jr_pow,Nat.cast_ofNat]
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simp only [Mode.cost,show 3*(3*κ) = 9*κ by ring]
  exact nine_scale ho hl hle hp hy φ

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
