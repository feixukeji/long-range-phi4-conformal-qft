import ConformalQFT.GriffithsDensity
import ConformalQFT.GriffithsSigns

/-! Independent sign changes at the sites, and the first correlation inequality. -/

namespace ConformalQFT.Lattice.Griffiths

open MeasureTheory

noncomputable section

abbrev Signs (E : Finset Site) := E → ℤˣ

variable {E : Finset Site} {G : Type} [CommGroup G] [Fintype G]
  {s g m h : ℝ} {n : ℕ}

def coord (i : E) : Signs E →* ℝ where
  toFun e := ((e i : ℤ) : ℝ)
  map_one' := by simp
  map_mul' e d := by simp

lemma coord_sq (i : E) (e : Signs E) : coord i e * coord i e = 1 := by
  rw [← map_mul, show e * e = 1 from funext fun j => Int.units_mul_self (e j), map_one]

def flip (e : Signs E) : Space E →ₗ[ℝ] Space E where
  toFun t i := coord i e * t i
  map_add' t u := by ext i; simp [mul_add]
  map_smul' r t := by ext i; simp [mul_left_comm]

lemma flip_apply (e : Signs E) (t : Space E) (i : E) : flip e t i = coord i e * t i := rfl

lemma flip_twice (e : Signs E) (t : Space E) : flip e (flip e t) = t := by
  ext i
  rw [flip_apply, flip_apply, ← mul_assoc, coord_sq, one_mul]

lemma flip_sq (e : Signs E) (t : Space E) (i : E) : (flip e t i)^2 = (t i)^2 := by
  rw [flip_apply, mul_pow, sq (coord i e), coord_sq, one_mul]

def anchor (t : Space E) : Signs E := fun i => if 0 ≤ t i then 1 else -1

lemma good_flip_comp (t : Space E) (i : E) (a : G) (π : G →* Signs E)
    (ha : π a = anchor t) : Good a (fun e => flip (π e) t i) := by
  refine good_character ((coord i).comp π) (t i) (coord_sq _ _) ?_
  rw [MonoidHom.comp_apply, ha]
  by_cases hi : 0 ≤ t i
  · simp [coord, anchor, hi]
  · simpa [coord, anchor, hi] using (lt_of_not_ge hi).le

lemma good_flip (t : Space E) (i : E) : Good (anchor t) (fun e => flip e t i) :=
  good_flip_comp t i (anchor t) (MonoidHom.id _) rfl

private lemma good_single (s g m : ℝ) (hh : 0 ≤ h) (t : Space E) (i : E) :
    Good (anchor t) (fun e => Real.exp (single s g m h (flip e t i))) := by
  let c := B s g m - A s g m * (t i)^2 - g * (t i)^4
  refine (((Good.const hh).mul (good_flip t i)).exp.mul
    (Good.const (Real.exp_pos c).le)).congr fun e => ?_
  rw [← Real.exp_add, single, show (flip e t i)^4 = ((flip e t i)^2)^2 by ring, flip_sq]
  unfold c
  congr 1
  ring

lemma good_weight (hs : s ∈ Set.Ioo (0:ℝ) 1) (g m : ℝ) (hh : 0 ≤ h) (t : Space E) :
    Good (anchor t) (fun e => W s g m h (flip e t)) := by
  unfold W logW
  refine Good.exp_sum Finset.univ (fun i e =>
    (∑ j : E, J s i j * flip e t i * flip e t j) + single s g m h (flip e t i)) ?_
  intro i
  simp only [Real.exp_add]
  refine Good.mul (Good.exp ?_) (good_single s g m hh t i)
  exact Good.sum Finset.univ (fun j e => J s i j * flip e t i * flip e t j) fun j =>
    ((Good.const (J_nonneg hs i j)).mul (good_flip t i)).mul (good_flip t j)

lemma good_obs (t : Space E) (x : Fin n → Site) :
    Good (anchor t) (fun e => obs E x (flip e t)) := by
  refine Good.prod Finset.univ (fun i e => replace E 0 (flip e t) (x i)) fun i => ?_
  by_cases hi : x i ∈ E
  · simp only [replace, dif_pos hi]
    exact good_flip t _
  · simp only [replace, dif_neg hi, Pi.zero_apply]
    exact Good.const le_rfl

lemma moment_nonneg (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hh : 0 ≤ h)
    (E : Finset Site) (x : Fin n → Site) :
    0 ≤ ∫ t : Space E, W s g m h t * obs E x t := by
  refine integral_of_signs flip flip_twice (moment_integrable hs hg m h E x) fun t => ?_
  exact ⟨anchor t, (good_weight hs g m hh t).mul (good_obs t x)⟩

end
end ConformalQFT.Lattice.Griffiths
