import ConformalQFT.TwistRootData

/-! Joint regulators on a union of fibres. The representatives are those
selected by their parents; the gradient estimate applies directly to that
union, also when it is not a lift of the contact graph. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Mode reg G lower upper rep reduce_rep children down parent)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {a L : ℕ} {κ α ε : ℝ} {φ f ψ ζ : Sm} {h : ℝ} {X : Finset (Volume.Site a)}

def joint (L : ℕ) (κ α : ℝ) (Y : Finset (Volume.Site (a*L))) (ψ ζ : Sm) :=
  ∏ x ∈ Y, Mode.joint.reg 6 κ α ψ ζ (lower L (rep (a := a)) x)

def full (L : ℕ) [NeZero a] [NeZero L] (ε κ : ℝ) (X : Finset (Volume.Site a)) (φ ζ : Sm) :=
  joint L κ (fluctuationStrength L ε κ) (children L X) (down L ε φ) ζ

lemma joint_pos (L : ℕ) (κ α : ℝ) (X : Finset (Volume.Site (a*L))) (ψ ζ : Sm) :
    0 < joint L κ α X ψ ζ := prod_pos fun _ _ => Mode.reg_pos ..

lemma one_G (hk : 0 ≤ κ) (φ : Sm) (x : Blk) : 1 ≤ G 6 κ φ x := by
  simpa [G] using Volume.G_le hk φ x

lemma joint_single (hk : 0 ≤ κ) (ha : 0 ≤ α) (x : Blk) (ψ ζ : Sm) :
    G 6 κ (ζ+ψ) x ≤ Mode.joint.reg 6 κ α ψ ζ x := by
  have ht : 1 ≤ Real.exp (α * qI x LinearMap.id ζ) :=
    Real.one_le_exp (mul_nonneg ha (integral_nonneg fun _ => sq_nonneg _))
  exact (le_mul_of_one_le_right (zero_le_one.trans (one_G hk (ζ+ψ) x)) (one_G hk ψ x)).trans
    (le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (one_le_mul_of_one_le_of_one_le (one_G hk ζ x) ht))

lemma joint_mono (hk : 0 ≤ κ) (ha : 0 ≤ α) {X Y : Finset (Volume.Site (a*L))}
    (hs : X ⊆ Y) (ψ ζ : Sm) : joint L κ α X ψ ζ ≤ joint L κ α Y ψ ζ :=
  prod_le_prod_of_subset_of_one_le hs (fun _ _ => (Mode.reg_pos ..).le)
    (fun _ _ _ => (one_G hk _ _).trans (joint_single hk ha _ _ _))

variable [NeZero a] [NeZero L]

lemma Direction.down (hf : Direction h X f) (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) :
    Direction h (children L X) (Volume.down L ε f) := by
  refine ⟨down_twisted ho.pos ε hf.1,fun x hx => ?_⟩
  rw [Volume.mem_child_chart,Volume.parent_reduce] at hx
  exact (Volume.C2_down ho (show 0 ≤ scalingDimension ε by unfold scalingDimension; linarith [he.2])
    x f).trans (hf.2 _ hx)

lemma joint_large (hk : 0 ≤ κ) (ha : 0 ≤ α) (Y : Finset (Volume.Site (a*L)))
    (hp : twistedField (↑(a*L):ℝ) (ψ+ζ)) :
    reg κ Y (ψ+ζ) ≤ joint L κ α Y ψ ζ := by
  refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun x _ => ?_
  rw [← G_twisted hp (Volume.residue_lower reduce_rep x),add_comm ψ]
  exact joint_single hk ha _ _ _

lemma joint_eq (L : ℕ) [NeZero L] (κ α : ℝ) (Y : Finset (Volume.Site (a*L))) (ψ ζ : Sm) :
    let R := restrictSmooth 6 (by decide) (Y.image (lower L (rep (a := a))))
    joint L κ α Y ψ ζ = jointReg κ α (R ζ) (R ψ) := by
  intro R
  unfold R joint
  rw [jointReg,← map_add,Volume.fluct_prod,largeReg_restrictSmooth,largeReg_restrictSmooth,
    ← prod_mul_distrib,← prod_mul_distrib,prod_image (Volume.lower_inj reduce_rep).injOn]
  rfl

omit [NeZero L] in
lemma shrink_factor (hl : 180 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) :
    3 * (L:ℝ)^(1-2*scalingDimension ε) ≤ 1 := by
  have hL : (180:ℝ) ≤ L := by exact_mod_cast hl
  have hp : (1:ℝ) ≤ L := by linarith
  have h : 3 ≤ (L:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    linarith
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (show 1-2*scalingDimension ε ≤ -(1/3:ℝ)
      by unfold scalingDimension; linarith [he.2])) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv]
  exact div_le_one_of_le₀ h (by positivity)

lemma reg_scale (ho : Odd L) (hl : 180 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) (1/5))
    (hk : 0 < κ) (X : Finset (Volume.Site a)) (φ : Sm) :
    (∏ x ∈ children L X, G 6 (3*κ) (down L ε φ) (lower L rep x)) ≤ reg κ X φ := by
  let Y := (children L X).image (lower L (rep (a := a)))
  let Z := X.image (upper rep)
  have hy : ∀ y ∈ Y, y.lev = 0 := by
    intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; rfl
  have hz : ∀ y ∈ Z, y.lev = 1 := Volume.upper_level _ _
  have hs : ∀ y ∈ Y, up (L := L) y ∈ Z := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [Volume.up_lower]
    exact mem_image_of_mem _ (Volume.mem_child_chart.mp hi)
  let v := restrictSmooth 6 (by decide) Z φ
  have hu := (gradientEnergy_shrink ho (by decide : 2 ≤ 6) hs hy hz (scalingDimension ε) v).trans
    (mul_le_mul_of_nonneg_left (energy_subset v _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have h : largeReg (3*κ) (shrinkField ho (scalingDimension ε) hs v) ≤ largeReg κ v := by
    unfold largeReg
    rw [Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*κ)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (shrink_factor hl he)
      (mul_nonneg hk.le (GaussianSquare.grad_nonneg v))]
  unfold v at h
  rw [shrinkField_restrictSmooth,largeReg_restrictSmooth,largeReg_restrictSmooth,
    prod_image (Volume.lower_inj reduce_rep).injOn,prod_image (Volume.upper_inj reduce_rep).injOn] at h
  exact h

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)

theorem full_integral (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ha : Odd a) (ho : Odd L)
    (hl : 180 ≤ L) (hsize : 3 ≤ a) (k : ℕ) (hk : 27*κ ∈ Set.Ioc 0
      (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose)
    (X : Finset (Volume.Site a)) (φ : Sm) :
    let γ := boxNoise hs F (power ε) ha ho k
    Integrable (full L ε κ X φ) γ ∧ (∫ ζ, full L ε κ X φ ζ ∂γ) ≤
      2^(children L X).card * reg κ X φ := by
  have hp : 0 < κ := by linarith [hk.1]
  have h := box_regulator hs hr hB hF hn he ha ho (by omega) hsize k hk
    ⟨hp,le_rfl⟩ .joint (down L ε φ) (children L X)
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (reg_scale ho hl he hp X φ) (by positivity))⟩

end
end ConformalQFT.Lattice.Mesh.Quotient
