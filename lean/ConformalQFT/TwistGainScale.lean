import ConformalQFT.TwistGainLine

/-! Scaling on the quotient. Representatives can change a sign, which
does not affect either the C² seminorm or the gradient regulator. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (reg rep reduce reduce_rep parent children lower upper down)
noncomputable section
set_option maxHeartbeats 1500000
local instance (priority := high) siteEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} {ε κ r : ℝ} {φ : Sm} {X : Finset (Volume.Site a)}

def blocks (X : Finset (Volume.Site a)) := X.image (upper rep)

abbrev patch (X : Finset (Volume.Site a)) := restrictSmooth 6 (by decide) (blocks X)

def size (X : Finset (Volume.Site a)) (φ : Sm) :=
  directionNorm 6 (by decide) (blocks X) (patch X φ)

lemma size_nn (X : Finset (Volume.Site a)) (φ : Sm) : 0 ≤ size X φ := apply_nonneg _ _

variable [NeZero a]

lemma patch_dir (hf : Dir r X φ) (hr : 0 ≤ r) : size X φ ≤ r := by
  refine directionNorm_restrict_le φ hr ?_
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact hf.2 (rep i) (by rwa [reduce_rep])

lemma dir_size (X : Finset (Volume.Site a)) (hp : twistedField a φ) : Dir (size X φ) X φ := by
  refine ⟨hp,fun x hx => ?_⟩
  let i := reduce a x
  let t := x - rep i
  have ht : reduce a t = 0 := by
    rw [show reduce a t = reduce a x - reduce a (rep i) by funext j; exact Int.cast_sub _ _,
      reduce_rep]
    exact sub_self i
  refine C2_le φ (size_nn ..) fun b hb y hy => ?_
  have hy' : y - Volume.offset t ∈ Flow.FC.cube (rep i) := by
    refine mem_cube.mpr fun l => ?_
    change |y l - ((x l - rep i l : ℤ):ℝ) - (rep i l:ℝ)| ≤ _
    rw [Int.cast_sub,sub_sub_eq_add_sub]
    convert mem_cube.mp hy l using 2
    ring
  have h : |(pa b (shiftSmooth (Volume.offset t) φ) : E3 → ℝ) y| ≤ size X φ := by
    rw [pa_shiftSmooth,shiftSmooth_apply]
    let z : blocks X := ⟨upper rep i,mem_image_of_mem _ hx⟩
    let j : ↥(mi 2) := ⟨b,mem_mi.mpr hb⟩
    have hh := trace_le_direction (patch X φ) z j hy'
    rw [patch,trace_restrictSmooth φ z j hy'] at hh
    exact hh
  rcases offset_twisted hp ht with e|e
  · rwa [e] at h
  rw [e,map_neg] at h
  change |-(pa b φ : E3 → ℝ) y| ≤ _ at h
  rwa [abs_neg] at h

lemma reg_patch (κ : ℝ) (X : Finset (Volume.Site a)) (φ : Sm) :
    largeReg κ (patch X φ) = reg κ X φ := by
  rw [patch,largeReg_restrictSmooth,blocks,prod_image (Volume.upper_inj reduce_rep).injOn]
  rfl

lemma reg_half (κ : ℝ) (X : Finset (Volume.Site a)) (φ : Sm) :
    reg (κ/2) X φ * reg (κ/2) X φ = reg κ X φ := by
  rw [← reg_patch,← reg_patch,largeReg,largeReg,← Real.exp_add]
  congr 1
  ring

omit [NeZero a] in
lemma scale_C2 (ho : Odd L) (ε : ℝ) (x : Volume.Grid) (φ : Sm) :
    C2 x (down L ε φ) ≤ (L:ℝ)^(-scalingDimension ε) *
      C2 (ConformalPhi4.Lattice.par L x) φ := by
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  refine C2_le _ (mul_nonneg (by positivity) (apply_nonneg _ _)) fun b hb y hy => ?_
  have hz := shrink_cube ho (Volume.block 0 x) ⟨y,hy,rfl⟩
  rw [down,pa_scl,scl_apply,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (L:ℝ)^(-scalingDimension ε) * (L:ℝ)⁻¹ ^ (b 0 + b 1 + b 2)),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp))).trans (le_C2 φ hb hz))
    (by positivity)

variable [NeZero L] {Y : Finset (Volume.Site (a*L))}

lemma Dir.downward (ho : Odd L) (hf : Dir r X φ) (hs : Y ⊆ children L X) (ε : ℝ) :
    Dir ((L:ℝ)^(-scalingDimension ε)*r) Y (down L ε φ) := by
  refine ⟨down_twisted ho.pos ε hf.1,fun x hx => ?_⟩
  have h := Volume.mem_child_chart.mp (hs hx)
  rw [Volume.parent_reduce] at h
  exact (scale_C2 ho ε x φ).trans (mul_le_mul_of_nonneg_left (hf.2 _ h) (by positivity))

lemma reg_down (ho : Odd L) (hk : 0 < κ)
    (hc : 4*(L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2)
    (hp : twistedField a φ) (hs : Y ⊆ children L X) :
    reg (4*κ) Y (down L ε φ) ≤ reg (κ/2) X φ := by
  let U := Y.image (lower L rep)
  have hy : ∀ y ∈ U, y.lev = 0 := by
    intro y h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; rfl
  have hz : ∀ z ∈ blocks X, z.lev = 1 := Volume.upper_level _ _
  have hu : ∀ y ∈ U, up (L := L) y ∈ blocks X := by
    intro y h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [Volume.up_lower]
    exact mem_image_of_mem _ (Volume.mem_child_chart.mp (hs hi))
  let v := patch X φ
  have he := (gradientEnergy_shrink ho (by decide : 2 ≤ 6) hu hy hz
    (scalingDimension ε) v).trans
      (mul_le_mul_of_nonneg_left (energy_subset v _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hh : largeReg (4*κ) (shrinkField ho (scalingDimension ε) hu v) ≤ largeReg (κ/2) v := by
    rw [largeReg,largeReg,Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*κ)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc
      (mul_nonneg hk.le (GaussianSquare.grad_nonneg v))]
  unfold v patch at hh
  rw [shrinkField_restrictSmooth,largeReg_restrictSmooth] at hh
  unfold U at hh
  rw [prod_image (Volume.lower_inj reduce_rep).injOn] at hh
  rw [← reg_patch (κ/2) X φ]
  refine le_trans (le_of_eq ?_) hh
  exact prod_congr rfl fun i _ => (G_twisted (down_twisted ho.pos ε hp)
    (Volume.residue_lower reduce_rep i) _).symm

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
