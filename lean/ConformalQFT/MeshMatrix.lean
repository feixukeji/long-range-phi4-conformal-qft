import ConformalQFT.MeshMatrixReal
import Mathlib.Analysis.Matrix.Order

/-! Simultaneous Fourier diagonalization of all powers of the twisted
lattice Laplacian. The half-integer shift excludes a zero eigenvalue. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Matrix

namespace Grid

noncomputable section

def modes (N : ℕ) : Matrix (Box N) (Box N) ℂ :=
  Matrix.of fun i k => character N k.val i.val

def dual (N : ℕ) : Matrix (Box N) (Box N) ℂ := ((N:ℂ)^3)⁻¹ • (modes N)ᴴ

def eigen (N : ℕ) (s : ℝ) : Matrix (Box N) (Box N) ℂ :=
  diagonal fun k => (↑((symbol (momentum N k.val))^s : ℝ) : ℂ)

lemma dual_modes {N : ℕ} (hN : Odd N) : dual N * modes N = 1 := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  rw [dual, Matrix.smul_mul]
  ext i j
  have he := site_sum hN j.property i.property
  rw [Finset.sum_subtype _ (fun x => Iff.rfl : ∀ x, x ∈ cube (N/2) ↔ x ∈ cube (N/2))] at he
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [modes, Matrix.conjTranspose_apply, Matrix.of_apply, mul_comm (star _)]
  rw [he]
  by_cases h : i = j
  · subst j
    simp [hn]
  · simp [h, show j.val ≠ i.val from fun he' => h (Subtype.ext he'.symm)]

lemma eigen_mul {N : ℕ} (hN : Odd N) (s t : ℝ) : eigen N s * eigen N t = eigen N (s+t) := by
  rw [eigen, eigen, eigen, diagonal_mul_diagonal]
  congr 1
  funext k
  rw [Real.rpow_add (momentum_mem hN k.property).2.2, Complex.ofReal_mul]

set_option maxHeartbeats 1000000 in
lemma diagonalization {N : ℕ} (hN : Odd N) (s : ℝ) :
    Complex.ofRealHom.mapMatrix (operator N s) = modes N * eigen N s * dual N := by
  rw [dual, Matrix.mul_smul]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  change (↑((∑ k ∈ cube (N/2), (symbol (momentum N k))^s *
    harmonic (i.val-j.val) (momentum N k)) / (N:ℝ)^3 : ℝ) : ℂ) = _
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_inv_mul,
    real_sum hN (fun x => x^s), Finset.sum_subtype _
      (fun x => Iff.rfl : ∀ x, x ∈ cube (N/2) ↔ x ∈ cube (N/2))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eigen, Matrix.mul_diagonal, Matrix.conjTranspose_apply, character_sub]
  simp only [modes, Matrix.of_apply]
  rw [mul_left_comm, mul_assoc]

lemma cast_injective (N : ℕ) :
    Function.Injective (Complex.ofRealHom.mapMatrix :
      Matrix (Box N) (Box N) ℝ →+* Matrix (Box N) (Box N) ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

end
end Grid

open Grid

theorem operator_add {N : ℕ} (hN : Odd N) (s t : ℝ) :
    operator N s * operator N t = operator N (s+t) := by
  apply cast_injective N
  rw [map_mul, diagonalization hN, diagonalization hN, diagonalization hN,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (dual N) (modes N),
    dual_modes hN, Matrix.mul_one, Matrix.mul_assoc (modes N), eigen_mul hN]

theorem operator_zero {N : ℕ} (hN : Odd N) : operator N 0 = 1 := by
  apply cast_injective N
  have he : eigen N 0 = 1 := by simp [eigen, diagonal_one]
  rw [map_one, diagonalization hN, he, Matrix.mul_one]
  exact mul_eq_one_comm.mp (dual_modes hN)

theorem operator_inverse {N : ℕ} (hN : Odd N) (s : ℝ) : (operator N s)⁻¹ = operator N (-s) :=
  Matrix.inv_eq_right_inv (by rw [operator_add hN, add_neg_cancel, operator_zero hN])

lemma operator_hermitian (N : ℕ) (s : ℝ) : (operator N s).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [star_trivial, operator, Matrix.of_apply]
  have he (p : R3) : harmonic (j.val-i.val) p = harmonic (i.val-j.val) p := by
    rw [← neg_sub i.val j.val]
    simp only [harmonic, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Real.cos_neg]
  simp only [he]

theorem operator_positive {N : ℕ} (hN : Odd N) (s : ℝ) : (operator N s).PosDef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (operator N (s/2))
  rw [show (operator N (s/2))ᴴ = operator N (s/2) from operator_hermitian N _,
    operator_add hN, add_halves] at hp
  exact hp.posDef_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr
    ⟨operator N (-s), by rw [operator_add hN, add_neg_cancel, operator_zero hN]⟩)

end ConformalQFT.Lattice.Mesh
