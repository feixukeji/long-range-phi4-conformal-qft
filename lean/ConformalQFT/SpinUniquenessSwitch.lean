import ConformalQFT.SpinUniquenessPartitions

/-! Local switching identity in the original two copies. Fourier
transformation on the color space changes the equal-color constraint
into the even-parity constraint, with weights independent of the split. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
open private Griffiths.preserves from ConformalQFT.GriffithsSigns
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι]

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

@[simp] lemma sign_zero : sign 0 = 1 := if_pos rfl
@[simp] lemma sign_one : sign 1 = -1 := if_neg one_ne_zero

lemma sign_add (b d : Bit) : sign (b+d) = sign b * sign d := by
  rcases bit_cases b with rfl|rfl <;> rcases bit_cases d with rfl|rfl <;>
    simp [bit_twice]

omit [Fintype ι] in
lemma sign_sum (u : ι → Bit) (E : Finset ι) : sign (∑ i ∈ E, u i) = ∏ i ∈ E, sign (u i) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sign_add,ih]

def allows (P : Setoid ι) (b : ι → Bit) :=
  ∀ u, compatible P u → ∑ i, b i * u i = 0

def character (b u : ι → Bit) := sign (∑ i, b i * u i)

lemma character_sum (H : Subring (ι → Bit)) (b : ι → Bit) :
    (∑ u ∈ colors H, character b u) =
      if allows (partition H) b then ((colors H).card : ℝ) else 0 := by
  split
  next hb =>
    have hh : ∀ u ∈ colors H, character b u = 1 := fun u hu => by
      rw [character,hb u ((compatible_iff _ _).mpr ((mem_colors _ _).mp hu)),sign_zero]
    rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,mul_one]
  next hb =>
    unfold allows at hb
    push Not at hb
    obtain ⟨v,hv,hne⟩ := hb
    have hv' := (compatible_iff _ _).mp hv
    have he (u : ι → Bit) : character b (u+v) = -character b u := by
      simp only [character,Pi.add_apply,mul_add,Finset.sum_add_distrib,sign_add]
      rw [show sign (∑ i, b i * v i) = -1 from if_neg hne,mul_neg_one]
    have ht : (∑ u ∈ colors H, character b (u+v)) = ∑ u ∈ colors H, character b u := by
      refine Finset.sum_bij (fun u _ => u+v)
        (fun u hu => (mem_colors _ _).mpr (H.add_mem ((mem_colors _ _).mp hu) hv'))
        (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
      exact fun u hu => ⟨u-v,(mem_colors _ _).mpr (H.sub_mem ((mem_colors _ _).mp hu) hv'),
        sub_add_cancel _ _⟩
    simp only [he,Finset.sum_neg_distrib] at ht
    linarith

def split : Plane →ₗ[ℝ] Plane where
  toFun v i := (v 0 + sign i * v 1) / Real.sqrt 2
  map_add' v u := by ext i; simp; ring
  map_smul' a v := by ext i; simp; ring

lemma split_apply (v : Plane) (i : Bit) :
    split v i = (v 0 + sign i * v 1) / Real.sqrt 2 := rfl

lemma split_twice : Function.Involutive split := by
  intro v
  funext i
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases bit_cases i with rfl|rfl <;> simp only [split_apply,sign_zero,sign_one] <;>
    field_simp <;> rw [he] <;> ring

def original (a g : ℝ) (x : Plane) :=
  Real.exp (-a * (x 0)^2 - g * (x 0)^4 - a * (x 1)^2 - g * (x 1)^4)

lemma split_density (a g : ℝ) (v : Plane) :
    original a g (split v) = density (a/2) (g/4) v := by
  simp only [original,split_apply,sign_zero,sign_one,one_mul,neg_mul,← sub_eq_add_neg,
    div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h4]
  rw [density,← potential_identity]
  congr 1
  ring

lemma split_prod (b : ι → Bit) (v : Plane) :
    (∏ i, split v (b i)) =
      (Real.sqrt 2)⁻¹ ^ Fintype.card ι * ∑ u : ι → Bit, character b u * ∏ i, v (u i) := by
  have he (i : ι) : split v (b i) =
      (Real.sqrt 2)⁻¹ * ∑ j, sign (b i * j) * v j := by
    have hu : (Finset.univ : Finset Bit) = {0,1} := by decide
    simp [hu,split_apply,div_eq_inv_mul]
  simp_rw [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  rw [Fintype.prod_sum]
  simp only [character,sign_sum,Finset.prod_mul_distrib]

def doubleMoment (a g : ℝ) (b : ι → Bit) := ∫ x, original a g x * ∏ i, x (b i)

lemma moment_transform (a : ℝ) {g : ℝ} (hg : 0 < g) (b : ι → Bit) :
    doubleMoment a g b = (Real.sqrt 2)⁻¹ ^ Fintype.card ι *
      ∑ u, character b u * vertex (a/2) (g/4) u := by
  have hm : MeasurePreserving split volume volume := Griffiths.preserves _ split_twice
  have he : MeasurableEmbedding split :=
    (show Plane ≃ᵐ Plane from ⟨split_twice.toPerm _,hm.measurable,hm.measurable⟩).measurableEmbedding
  rw [doubleMoment,← hm.integral_comp he]
  have h (v : Plane) : original a g (split v) * (∏ i, split v (b i)) =
      (Real.sqrt 2)⁻¹ ^ Fintype.card ι *
        ∑ u, character b u * (density (a/2) (g/4) v * ∏ i, v (u i)) := by
    rw [split_density,split_prod,mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [h,integral_const_mul]
  rw [integral_finsetSum _ fun u _ =>
    (port_int (a/2) (show 0 < g/4 by positivity) u).const_mul (character b u)]
  simp only [integral_const_mul,vertex]

/-- The same weights work for every coloring of the half-edges.
The admissibility test checks parity on every union of blocks. -/
theorem local_switching (ι : Type) [Fintype ι] (a : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Setoid ι) (w : J → ℝ),
      (∀ j, evenBlocks (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ b, doubleMoment a g b = ∑ j, if allows (P j) b then w j else 0 := by
  obtain ⟨J,hJ,H,w,hH,hw,he⟩ := vertex_mixture (a/2) (show 0 < g/4 by positivity)
    (fun i : ι => Pi.evalRingHom (fun _ => Bit) i)
  let C := (Real.sqrt 2)⁻¹ ^ Fintype.card ι
  refine ⟨J,hJ,fun j => partition (H j),fun j => C * (w j * (colors (H j)).card),
    fun j => even_of_sum _ (hH j),fun j => mul_nonneg (by unfold C; positivity)
      (mul_nonneg (hw j) (Nat.cast_nonneg _)),fun b => ?_⟩
  have hv (u : ι → Bit) : vertex (a/2) (g/4) u = ∑ j, w j * mask (H j) u := he u
  rw [moment_transform a hg]
  simp_rw [hv,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ u, C * (character b u * (w j * mask (H j) u))) = _
  simp_rw [mul_left_comm (character b _) (w j),← Finset.mul_sum,dot_mask,character_sum]
  split <;> simp [C]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
