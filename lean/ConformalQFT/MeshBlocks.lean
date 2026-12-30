import ConformalQFT.LatticeDefinitions

/-! Unit blocks on the mesh of spacing `H⁻¹`. For odd `H` every site
has a unique center, and the center map composes under subdivision. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ConformalPhi4 Set

noncomputable section

def sites (H : ℕ) (b : Site) := (cube (H/2)).image (fun z => H • b + z)

noncomputable def point (H : ℕ) (z : Site) : R3 := (H:ℝ)⁻¹ • embed z

private lemma odd_width {H : ℕ} (hH : Odd H) : 2 * (H/2) + 1 = H := by
  obtain ⟨k, hk⟩ := hH.exists_bit1
  omega

private lemma site_mul (H : ℕ) (b : Site) (i : Fin 3) :
    (H • b) i = (H:ℤ) * b i := by
  change H • (b i) = _
  rw [nsmul_eq_mul]

lemma mem_sites (H : ℕ) (b z : Site) :
    z ∈ sites H b ↔ ∀ i, |z i - (H:ℤ) * b i| ≤ ((H/2 : ℕ) : ℤ) := by
  have he : z ∈ sites H b ↔ z - H • b ∈ cube (H/2) := by
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rwa [add_sub_cancel_left]
    · exact fun hz => Finset.mem_image.mpr ⟨_, hz, add_sub_cancel _ _⟩
  simp only [he, cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply, site_mul, abs_le]

private lemma coord_dist {H : ℕ} (hH : Odd H) (b z : Site) (i : Fin 3) :
    |point H z i - embed b i| = ((|z i - (H:ℤ) * b i| : ℤ) : ℝ) / H := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  have he : point H z i - embed b i = ((z i - (H:ℤ) * b i : ℤ) : ℝ) / H := by
    change (H:ℝ)⁻¹ * (z i : ℝ) - (b i : ℝ) = _
    push_cast
    field_simp
  rw [he, abs_div, abs_of_pos hh, Int.cast_abs]

theorem in_block {H : ℕ} (hH : Odd H) (b z : Site) :
    z ∈ sites H b ↔ ∀ i, |point H z i - embed b i| < 1/2 := by
  rw [mem_sites]
  refine forall_congr' fun i => ?_
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  rw [coord_dist hH, div_lt_div_iff₀ hh (by norm_num), one_mul]
  have hw := odd_width hH
  norm_cast
  omega

theorem no_seam {H : ℕ} (hH : Odd H) (b z : Site) (i : Fin 3) :
    |point H z i - embed b i| ≠ 1/2 := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  intro he
  rw [coord_dist hH, div_eq_div_iff hh.ne' (by norm_num), one_mul] at he
  norm_cast at he
  have hw := odd_width hH
  omega

/-- Euclidean division rounds to the block center also at negative coordinates. -/
def blockIndex (H : ℕ) (z : Site) : Site := fun i => (z i + ((H/2 : ℕ) : ℤ)) / (H:ℤ)

lemma mem_sites_iff_index {H : ℕ} (hH : Odd H) (b z : Site) :
    z ∈ sites H b ↔ blockIndex H z = b := by
  rw [mem_sites, funext_iff]
  refine forall_congr' fun i => ?_
  have hh : 0 < (H:ℤ) := by exact_mod_cast hH.pos
  have hw := odd_width hH
  rw [abs_le, blockIndex, Int.ediv_eq_iff_of_pos hh, mul_comm (b i)]
  omega

theorem partition {H : ℕ} (hH : Odd H) (z : Site) : ∃! b : Site, z ∈ sites H b :=
  ⟨blockIndex H z, (mem_sites_iff_index hH _ _).mpr rfl,
    fun b hb => ((mem_sites_iff_index hH b z).mp hb).symm⟩

private lemma card_offsets {H : ℕ} (hH : Odd H) : (cube (H/2)).card = H^3 := by
  rw [cube, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  have hw := odd_width hH
  omega

theorem volume {H : ℕ} (hH : Odd H) (b : Site) : (sites H b).card = H^3 := by
  rw [sites, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_offsets hH]

lemma point_translate {H : ℕ} (hH : Odd H) (b z : Site) :
    point H (H • b + z) = embed b + point H z := by
  have he : embed (H • b + z) = (H:ℝ) • embed b + embed z := by
    ext i
    change (((H • b + z) i : ℤ) : ℝ) = (H:ℝ) * (b i : ℝ) + (z i : ℝ)
    simp only [Pi.add_apply, site_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  rw [point, he, smul_add, inv_smul_smul₀ hh.ne', point]

private lemma sum_offsets (H : ℕ) : ∑ z ∈ cube (H/2), point H z = 0 := by
  have hm (z : Site) (hz : z ∈ cube (H/2)) : -z ∈ cube (H/2) := by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hz ⊢
    intro i
    specialize hz i
    omega
  refine (smul_eq_zero.mp (show (2:ℝ) • (∑ z ∈ cube (H/2), point H z) = 0 from ?_)).resolve_left
    two_ne_zero
  rw [two_smul, ← neg_eq_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun z => -z) (fun z => -z) hm hm
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) fun z _ => ?_
  have he : embed (-z) = -embed z := by
    ext i
    exact Int.cast_neg (z i)
  rw [point, point, he, smul_neg]

theorem barycenter {H : ℕ} (hH : Odd H) (b : Site) :
    ∑ z ∈ sites H b, point H z = ((H:ℝ)^3) • embed b := by
  rw [sites, Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]
  simp_rw [point_translate hH, Finset.sum_add_distrib, Finset.sum_const, card_offsets hH,
    sum_offsets, add_zero, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]

/-- The half-width of the product block is the sum of the two offsets,
with the outer offset measured in units of `H`. -/
lemma blockIndex_mul {L H : ℕ} (hL : Odd L) (hH : Odd H) (z : Site) :
    blockIndex (H*L) z = blockIndex L (blockIndex H z) := by
  have hw : H*L/2 = H/2 + H*(L/2) := by
    have hh := odd_width hH
    have hl := congrArg (H * ·) (odd_width hL)
    simp only [mul_add, mul_one, mul_left_comm H 2] at hl
    omega
  have hh : 0 < (H:ℤ) := by exact_mod_cast hH.pos
  funext i
  unfold blockIndex
  rw [hw, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← add_assoc,
    Int.ediv_mul_of_nonneg hh.le, Int.add_mul_ediv_left _ _ hh.ne']

theorem subdivision {L H : ℕ} (hL : Odd L) (hH : Odd H) (b : Site) :
    sites (H*L) b = (sites L b).biUnion (sites H) := by
  ext z
  simp only [Finset.mem_biUnion, mem_sites_iff_index (hH.mul hL), mem_sites_iff_index hL,
    mem_sites_iff_index hH, blockIndex_mul hL hH, exists_eq_right']

end
end ConformalQFT.Lattice.Mesh
