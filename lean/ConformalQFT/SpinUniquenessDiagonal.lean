import ConformalQFT.SpinUniquenessDisjoint

/-! A unit self-interaction can be inserted at every site by shifting
the quadratic coefficient in the single-site density. Thus diagonal
second moments can be tested by the same bridge inequality as bonds. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology Griffiths
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] [DecidableEq V] {E : Finset Site}

def loop (e : Bond V) := e.2 = some e.1
def diagonal (B : Set V) (e : Bond V) := e.1 ∈ B ∧ loop e
def rates (s h : ℝ) (e : Bond E) := strength s h e + ind (loop e)
def shiftA (s g m : ℝ) := (A s g m + 1) / 2

lemma rates_nn {s h : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h) :
    0 ≤ (rates s h : Bond E → ℝ) := fun e => add_nonneg (strength_nn hs hh e) (ind_nn _)

lemma rates_some (s h : ℝ) (i j : E) :
    rates s h (i,some j) = J s i j + (if j = i then 1 else 0) := by
  unfold rates strength ind loop
  simp

lemma rates_self (s h : ℝ) (i : E) : rates s h (i,some i) = 1 := by
  simp [rates_some,J,coupling]

lemma rates_none (s h : ℝ) (i : E) : rates s h (i,none) = h / Real.sqrt 2 := by
  simp [rates,strength,ind,loop]

omit [Fintype V] [DecidableEq V] in
lemma diag_support (B : Set V) : supported (diagonal B) B :=
  fun _ h => ⟨h.1,_,h.1,h.2⟩

lemma diagonal_sum (B : Set V) (G : Bond V → ℝ) :
    (∑ e, ind (diagonal B e) * G e) = ∑ i : B, G (i.val,some i.val) := by
  rw [Fintype.sum_prod_type,← Finset.sum_subtype (Finset.univ.filter fun i => i ∈ B)
    (by simp) (fun i => G (i,some i)),Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  by_cases hi : i ∈ B <;> simp [diagonal,ind,loop,hi,ite_mul]

lemma diagonal_obs (B : Set E) (s h : ℝ) (b d : Bit) (u : Field E) :
    sumObs (diagonal B) (rates s h) b d u =
      ∑ i : B, factor (i.val,some i.val) b d u := by
  simp only [sumObs,mul_assoc,diagonal_sum,rates_self,one_mul]

lemma augmented (s h : ℝ) (u : Field E) :
    interaction (rates s h) u = interaction (strength s h) u + total u := by
  have he (z : Bond E) : loop z ↔ diagonal univ z := by simp [diagonal]
  simp only [interaction,rates,add_mul,Finset.sum_add_distrib,he,diagonal_sum]
  congr 1
  have hv (i : E) : factor (i,some i) 0 0 u = radiusSq (u i) := by
    simp [factor_eq,component,radiusSq,sq]
  simp only [hv,total]
  refine Eq.trans ?_ (Fintype.sum_equiv (Equiv.Set.univ ↥E) (fun i => radiusSq (u i.val))
    (fun i => radiusSq (u i)) fun _ => rfl)
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma full_eq (s g m h : ℝ) (u : Field E) :
    fullWeight (fun _ => shiftA s g m) (g/4) (rates s h) u =
      fullWeight (fun _ => A s g m/2) (g/4) (strength s h) u := by
  have he (v : Plane) : density (shiftA s g m) (g/4) v * Real.exp (radiusSq v) =
      density (A s g m/2) (g/4) v := by
    rw [density,density,← Real.exp_add,shiftA]
    congr 1
    ring
  rw [fullWeight,augmented, Real.exp_add,mul_comm (Real.exp (interaction _ _)),← mul_assoc,
    total,Real.exp_sum,weight,← Finset.prod_mul_distrib]
  simp only [he]
  rfl

def normalization (s g m h : ℝ) (E : Finset Site) :=
  integralW (shiftA s g m) (g/4) (rates s h) (1 : Field E → ℝ)

lemma normal_eq (s g m h : ℝ) (E : Finset Site) :
    prefactor s g m E * normalization s g m h E =
      Griffiths.partition s g m h E * Griffiths.partition s g m 0 E := by
  simp only [normalization, integralW, Pi.one_apply,mul_one,full_eq]
  exact dual_partition _ _ _ _ _

lemma normal_pos {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (E : Finset Site) :
    0 < normalization s g m h E := by
  have ht := mul_pos (partition_pos hs hg m h E) (partition_pos hs hg m 0 E)
  rw [← normal_eq] at ht
  exact pos_of_mul_pos_right ht (Real.exp_pos _).le

def normInt (s g m h : ℝ) (F : Field E → ℝ) :=
  integralW (shiftA s g m) (g/4) (rates s h) F / normalization s g m h E

lemma norm_product {s g : ℝ} (_hs : s ∈ Ioo (0:ℝ) 1) (_hg : 0 < g) (m h : ℝ)
    (F G : Space E → ℝ) :
    normInt s g m h (fun u => F (duo u).1 * G (duo u).2) =
      (∫ t, F t ∂specification s g m h E 0) * (∫ t, G t ∂specification s g m 0 E 0) := by
  rw [normInt,← mul_div_mul_left _ _ (show prefactor s g m E ≠ 0 from (Real.exp_pos _).ne'),
    normal_eq,integralW]
  simp_rw [full_eq]
  rw [dual_integral,free_density,free_density,integral_tilted,integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,integral_div,W,Griffiths.partition]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma norm_one {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (E : Finset Site) :
    normInt s g m h (1 : Field E → ℝ) = 1 := div_self (normal_pos hs hg m h E).ne'

lemma norm_left {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (F : Space E → ℝ) :
    normInt s g m h (fun u => F (duo u).1) = ∫ t, F t ∂specification s g m h E 0 := by
  have := specification_probability hs hg m 0 E 0
  simpa using norm_product hs hg m h F (fun _ => 1)

lemma norm_right {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (F : Space E → ℝ) :
    normInt s g m h (fun u => F (duo u).2) = ∫ t, F t ∂specification s g m 0 E 0 := by
  have := specification_probability hs hg m h E 0
  simpa using norm_product hs hg m h (fun _ => 1) F

lemma wint_product {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    {F G : Space E → ℝ} (hf : Integrable F (specification s g m h E 0))
    (hj : Integrable G (specification s g m 0 E 0)) :
    WInt (shiftA s g m) (g/4) (rates s h) (fun u => F (duo u).1 * G (duo u).2) := by
  rw [free_density,integrable_tilted_iff (f := logW s g m h) (weight_integrable hs hg m h E)] at hf
  rw [free_density,integrable_tilted_iff (f := logW s g m 0) (weight_integrable hs hg m 0 E)] at hj
  have h' := ((duo_preserving E).integrable_comp_emb (duo_embedding E)).mpr (hf.mul_prod hj)
  have he (u : Field E) :
      (Real.exp (logW s g m h (duo u).1) • F (duo u).1) *
      (Real.exp (logW s g m 0 (duo u).2) • G (duo u).2) =
      prefactor s g m E * (fullWeight (fun _ => shiftA s g m) (g/4) (rates s h) u *
        (F (duo u).1 * G (duo u).2)) := by
    rw [smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,full_eq,← mul_assoc (prefactor s g m E),
      ← weight_formula]
    rfl
  simp only [Function.comp_def,he] at h'
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (show prefactor s g m E ≠ 0 from (Real.exp_pos _).ne')) _).mp h'

end
end ConformalQFT.Lattice.Uniqueness.Tangle
