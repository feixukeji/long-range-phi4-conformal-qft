import ConformalQFT.Griffiths

/-! A finite covering estimate for graph balls in the cubic lattice. -/

namespace ConformalQFT.Lattice.SpinTemper

open MeasureTheory Set

lemma mem_cube {x : Site} {n : ℕ} : x ∈ cube n ↔ ∀ i, -(n:ℤ) ≤ x i ∧ x i ≤ n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]

lemma card_cube (n : ℕ) : (cube n).card = (2*n+1)^3 := by
  rw [cube, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

lemma cube_double (n : ℕ) : (cube (2*n)).card ≤ 8 * (cube n).card := by
  rw [card_cube, card_cube]
  exact (Nat.pow_le_pow_left (show 2*(2*n)+1 ≤ 2*(2*n+1) by omega) 3).trans_eq
    (by rw [mul_pow]; norm_num)

private lemma cube_third (n : ℕ) : cube (n/3) ⊆ ball n := by
  intro x hx
  have h := mem_cube.mp hx
  refine Finset.mem_filter.mpr ⟨mem_cube.mpr (fun i => by specialize h i; omega), ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    show (x i).natAbs ≤ n / 3 by specialize h i; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  unfold distance
  omega

private lemma cube_ball (n : ℕ) : (cube (2*n)).card ≤ 729 * (ball n).card := by
  refine le_trans ?_ (Nat.mul_le_mul_left 729 (Finset.card_le_card (cube_third n)))
  rw [card_cube, card_cube]
  exact (Nat.pow_le_pow_left (show 2*(2*n)+1 ≤ 9*(2*(n/3)+1) by omega) 3).trans_eq
    (by rw [mul_pow]; norm_num)

noncomputable def around (x : Site) (n : ℕ) := (ball n).image (· + x)

private noncomputable def enlarged (x : Site) (n : ℕ) := (cube (2*n)).image (· + x)

lemma around_sum (f : Site → ℝ) (x : Site) (n : ℕ) :
    (∑ y ∈ around x n, f y) = ∑ z ∈ ball n, f (z+x) :=
  Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)

lemma around_subset {R n : ℕ} {x : Site} (hx : x ∈ cube R) (hn : n ≤ R) :
    around x n ⊆ cube (2*R) := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  refine mem_cube.mpr fun i => ?_
  have hx' := mem_cube.mp hx i
  have hz' := mem_cube.mp (Finset.mem_filter.mp hz).1 i
  rw [Pi.add_apply]
  omega

private lemma center_mem (x : Site) (n : ℕ) : x ∈ enlarged x n := by
  refine Finset.mem_image.mpr ⟨0, mem_cube.mpr (fun i => ?_), zero_add _⟩
  simp

/-- If two balls intersect, the center of the smaller one lies in the doubled
cube about the center of the larger one. -/
private lemma center_of_inter {x y z : Site} {n m : ℕ} (h : m ≤ n)
    (hx : z ∈ around x n) (hy : z ∈ around y m) : y ∈ enlarged x n := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨y-x, mem_cube.mpr (fun i => ?_), sub_add_cancel _ _⟩
  have hu' := mem_cube.mp (Finset.mem_filter.mp hu).1 i
  have hv' := mem_cube.mp (Finset.mem_filter.mp hv).1 i
  have he' := congrFun he i
  simp only [Pi.add_apply, Pi.sub_apply] at he' ⊢
  omega

private lemma card_removed (B : Finset Site) (x : Site) (n : ℕ) :
    (B.card : ℝ) ≤ ((B \ enlarged x n).card : ℝ) + 729 * (ball n).card := by
  have h : (B ∩ enlarged x n).card ≤ 729 * (ball n).card := by
    refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
    rw [enlarged, Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    exact cube_ball n
  have he := Finset.card_sdiff_add_card_inter B (enlarged x n)
  exact_mod_cast (show B.card ≤ (B \ enlarged x n).card + 729 * (ball n).card by omega)

/-- Greedy selection by decreasing radius, with the selected ball removed
from the available mass before the next step. -/
lemma packing (f : Site → ℝ) (hf : ∀ z, 0 ≤ f z) {c : ℝ} (hc : 0 ≤ c)
    (r : Site → ℕ) (B U : Finset Site)
    (hsub : ∀ x ∈ B, around x (r x) ⊆ U)
    (hbad : ∀ x ∈ B, c * (ball (r x)).card ≤ ∑ z ∈ around x (r x), f z) :
    c * B.card ≤ 729 * ∑ z ∈ U, f z := by
  induction B using Finset.strongInductionOn generalizing U with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => hf z)
    obtain ⟨x, hx, hmax⟩ := B.exists_max_image r hne
    let L := enlarged x (r x)
    let S := around x (r x)
    have hlt : B \ L ⊂ B := by
      refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨x, hx, ?_⟩
      exact fun h => (Finset.mem_sdiff.mp h).2 (center_mem x _)
    have hrest (y : Site) (hy : y ∈ B \ L) : around y (r y) ⊆ U \ S := by
      obtain ⟨hyB, hyL⟩ := Finset.mem_sdiff.mp hy
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨hsub y hyB hz,
        fun h => hyL (center_of_inter (hmax y hyB) h hz)⟩
    have hrec := ih _ hlt (U \ S) hrest fun y hy => hbad y (Finset.mem_sdiff.mp hy).1
    have he : (∑ z ∈ U \ S, f z) + ∑ z ∈ S, f z = ∑ z ∈ U, f z :=
      Finset.sum_sdiff (hsub x hx)
    have hcard : c * B.card ≤ c * ((B \ L).card + 729 * ((ball (r x)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (card_removed B x _) hc
    have hmass : c * (ball (r x)).card ≤ ∑ z ∈ S, f z := hbad x hx
    linarith only [hcard, hmass, hrec, he]

end ConformalQFT.Lattice.SpinTemper
