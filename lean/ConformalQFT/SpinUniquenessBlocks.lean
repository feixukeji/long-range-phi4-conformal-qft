import ConformalQFT.SpinUniquenessSquares

/-! Packing translates of one fixed test block, with an interior margin
growing to infinity. We use the disjoint-block bound to choose one
translate with small branch probability. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths SpinCompact SpinTemper
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

def stride (p : ℕ) := 2*p+1
def extent (p n : ℕ) := (stride p + 1)*n+p
def center (p : ℕ) (i : Site) : Site := fun z => (stride p : ℤ) * i z
def translated (D : Finset Site) (a : Site) (i : D) : Site := i.val + a
def region (E D : Finset Site) (a : Site) := {i : E | ∃ j : D, translated D a j = i.val}

variable {D E : Finset Site} {n p : ℕ} {s g m h C : ℝ}

lemma extent_card (p n : ℕ) :
    ((cube (extent p n)).card:ℝ) ≤ (↑(stride p+1) : ℝ)^3 * (cube n).card := by
  rw [card_cube,card_cube,← Nat.cast_pow,← Nat.cast_mul,Nat.cast_le,← mul_pow]
  refine Nat.pow_le_pow_left ?_ _
  unfold extent stride
  nlinarith

lemma block_mem (hD : D ⊆ cube p) (i : cube n) (x : D) :
    translated D (center p i.val) x ∈ cube (extent p n) := by
  refine mem_cube.mpr fun z => ?_
  obtain ⟨hu,hv⟩ := mem_cube.mp i.property z
  obtain ⟨hx,hy⟩ := mem_cube.mp (hD x.property) z
  simp only [translated,Pi.add_apply,center,extent,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  have hn := _root_.Int.natCast_nonneg (stride p)
  constructor <;> nlinarith

lemma margin (p : ℕ) (i : cube n) :
    (cube n).image (· + center p i.val) ⊆ cube (extent p n) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  refine mem_cube.mpr fun z => ?_
  obtain ⟨hu,hv⟩ := mem_cube.mp i.property z
  obtain ⟨hx,hy⟩ := mem_cube.mp hx z
  simp only [Pi.add_apply,center,extent,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  have hn := _root_.Int.natCast_nonneg (stride p)
  constructor <;> nlinarith

lemma region_disjoint (hD : D ⊆ cube p) (n : ℕ) (E : Finset Site) :
    Pairwise fun i j : cube n =>
      Disjoint (region E D (center p i.val)) (region E D (center p j.val)) := by
  intro i j h
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨u,hu⟩ ⟨v,hv⟩
  refine h (Subtype.ext (funext fun z => ?_))
  have he := congrFun (hu.trans hv.symm) z
  have hx := mem_cube.mp (hD u.property) z
  have hy := mem_cube.mp (hD v.property) z
  simp only [translated,Pi.add_apply,center,stride,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_ofNat] at he
  rcases lt_trichotomy (i.val z) (j.val z) with hl|hl|hl
  · nlinarith [show i.val z + 1 ≤ j.val z by omega]
  · exact hl
  · nlinarith [show j.val z + 1 ≤ i.val z by omega]

def placeEquiv (D E : Finset Site) (a : Site) (h : ∀ j : D, translated D a j ∈ E) :
    D ≃ region E D a :=
  Equiv.ofBijective (fun j => ⟨⟨_,h j⟩,j,rfl⟩) (by
    constructor
    · intro i j h
      have he : i.val + a = j.val + a := congrArg (fun y => y.val.val) h
      exact Subtype.ext (add_right_cancel he)
    rintro ⟨x,j,hj⟩
    exact ⟨j,Subtype.ext (Subtype.ext hj)⟩)

namespace Tangle

def starJ (s : ℝ) (D : Finset Site) (v : D) :=
  ∏ i : D, (J s v i + if i = v then 1 else 0)^2

lemma starJ_pos (hs : s ∈ Ioo (0:ℝ) 1) (D : Finset Site) (v : D) : 0 < starJ s D v := by
  refine Finset.prod_pos fun i _ => pow_pos ?_ _
  by_cases hi : i = v
  · rw [if_pos hi]
    exact add_pos_of_nonneg_of_pos (J_nonneg hs _ _) one_pos
  rw [if_neg hi,add_zero,J]
  exact div_pos ((ferromagnetic hs).1 _ (sub_ne_zero.mpr fun he => hi (Subtype.ext he.symm)))
    (by norm_num)

lemma starJ_eq (s h : ℝ) (v : D) (a : Site) (l : D ≃ region E D a)
    (hl : ∀ j : D, (l j).val.val = j.val + a) :
    (∏ z, rates s h (star (l v).val (fun j => (l j).val) z)) = starJ s D v := by
  rw [star_strength]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rates_some,J,J,hl,hl,add_sub_add_right_eq_sub]
  simp only [Subtype.val_inj,l.injective.eq_iff]

lemma choose_block (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ)
    (hc : 0 ≤ C) (D : Finset Site) (hD : D ⊆ cube p) (v : D)
    (M : ℕ) (hm : 0 < M) (hM : D.card ≤ M) :
    ∃ L > (0:ℝ), ∀ h ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
      ExpBound (finiteLaw s g m h (cube (extent p n))) 1 C →
      ExpBound (finiteLaw s g m 0 (cube (extent p n))) 1 C →
      ∃ i : cube n, forkProb s hg m h (region (cube (extent p n)) D (center p i.val)) ≤
        L * h + D.card * incidentCost s C / M := by
  have : Nonempty ↥D := ⟨v⟩
  obtain ⟨K,hK,hb⟩ := disjoint_bound (shiftA s g m) (show 0 < g/4 by positivity)
    (k := Fintype.card (↥D × Bit)) hm
  have hp := starJ_pos hs D v
  let R := (↑(stride p + 1):ℝ)^3
  let L := K / starJ s D v * R * (2000000*C)
  have hL : 0 ≤ L := by unfold L R; positivity
  refine ⟨L+1,by positivity,fun h hh n h1 h0 => ?_⟩
  let E := cube (extent p n)
  let A (i : cube n) := center p i.val
  let B (i : cube n) := region E D (A i)
  let l (i : cube n) := placeEquiv D E (A i) (Uniqueness.block_mem hD i)
  let x (i : cube n) := (l i v).val
  let y (i : cube n) (z : D) := (l i z).val
  have hcard (i : cube n) : Fintype.card (B i) = D.card := by
    refine Eq.trans ?_ (Fintype.card_coe D)
    exact Fintype.card_congr (l i).symm
  have hcov (i : cube n) (z : E) (hz : z ∈ B i) : z = x i ∨ ∃ j, y i j = z := by
    obtain ⟨j,hj⟩ := (l i).surjective ⟨z,hz⟩
    exact Or.inr ⟨j,congrArg Subtype.val hj⟩
  have hu := hb (rates_nn (E := E) hs hh.1.le) x y B (starJ s D v) hp
    (fun i => starJ_eq s h v (A i) (l i) (fun _ => rfl)) rfl
    (fun i => (hcard i).trans_le hM) (fun i => (l i v).property)
    (fun i z => (l i z).property) hcov (region_disjoint hD n E)
  let Z := normalization s g m h E
  have hz : 0 < Z := normal_pos hs hg m h E
  have hs1 := div_le_div_of_nonneg_right hu hz.le
  rw [Finset.sum_div,add_div,mul_div_assoc,Finset.sum_div] at hs1
  have htot : (∑ i, forkProb s hg m h (B i)) ≤
      ∑ _i : cube n, ((L+1)*h + D.card * incidentCost s C / M) := by
    rw [Finset.sum_add_distrib]
    refine hs1.trans (add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_))
    · have hE : (E.card:ℝ) ≤ R * (cube n).card := extent_card p n
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      have hh0 := hh.1.le
      refine (mul_le_mul_of_nonneg_left (external_budget hs hg hh0 h1 h0)
        (div_nonneg hK.le hp.le)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE
        (show 0 ≤ h * (2000000*C) by positivity)) (div_nonneg hK.le hp.le)).trans ?_
      unfold L
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (cube n).card) hh0]
    · rw [div_right_comm]
      have ht := touch_budget hs hg ⟨hh.1.le,hh.2⟩ hc h1 h0 (B i)
      rw [hcard] at ht
      exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)
  by_contra! hn
  have hne : Nonempty ↥(cube n) := ⟨⟨0,mem_cube.mpr fun _ => by simp⟩⟩
  exact htot.not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hn i)

end Tangle
end
end ConformalQFT.Lattice.Uniqueness
