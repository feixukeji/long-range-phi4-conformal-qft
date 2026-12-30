import ConformalQFT.SpinSharpGaussian

/-! The Gaussian transform of `n^4` ordinary signs at each site. The
field sign is retained in the configuration, and all other signs are
read relative to it. The normalization cancels in the moment ratios. -/
namespace ConformalQFT.Lattice.SpinSharp
open MeasureTheory Filter Topology Finset Real
noncomputable section
set_option maxHeartbeats 1250000

abbrev Micro (I : Type) (n : ℕ) := I × Fin (n^4)
abbrev Sample (I : Type) (n : ℕ) := Config (Option (Micro I n))

def unitScale (b : ℝ) (n : ℕ) := (b*n^3)⁻¹
def strength (b : ℝ) (n : ℕ) := (b*n)^2/2
def width (b : ℝ) (n : ℕ) := (b*n)⁻¹

variable {I : Type} {n : ℕ} {b : ℝ}
def readSign {V : Type} (p : Config (Option V)) (i : V) := spin p (some i) * spin p none
def block (b : ℝ) (p : Sample I n) (i : I) :=
  unitScale b n * ∑ k, readSign p (i,k)

private def gauge {V : Type} (p : Config (Option V)) : Config (Option V)
  | none => p none
  | some i => p (some i) * p none

private lemma gauge_twice {V : Type} : Function.Involutive (gauge (V := V)) := by
  intro p
  funext i
  cases i <;> simp [gauge,mul_assoc,Int.units_mul_self]

variable [Fintype I]

def uniform (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  ∏ _ : Option (Micro I n), (1/2 : ℝ)

def kernel (b : ℝ) (p : Sample I n) (y : I → ℝ) :=
  uniform I n * exp (strength b n * (Q (block b p) - Q (y-block b p)))

lemma uniform_pos (I : Type) [Fintype I] (n : ℕ) : 0 < uniform I n :=
  prod_pos fun _ _ => by norm_num

lemma kernel_pos (b : ℝ) (p : Sample I n) (y : I → ℝ) : 0 < kernel b p y :=
  mul_pos (uniform_pos ..) (exp_pos _)

lemma kernel_cont (b : ℝ) (p : Sample I n) : Continuous (kernel b p) := by
  unfold kernel Q
  fun_prop

private lemma half_exp (x : ℝ) :
    (∑ u : ℤˣ, 1/2 * exp (x * ((u:ℤ):ℝ))) = cosh x := by
  rw [show (univ : Finset ℤˣ) = {1,-1} from rfl, sum_insert (by decide),sum_singleton]
  simp [cosh_eq]
  ring

private lemma exponent_id (hb : 0 < b) (hn : 0 < n) (p : Sample I n) (y : I → ℝ) :
    strength b n * (Q (block b p) - Q (y-block b p)) =
    -strength b n * Q y + ∑ i : I, ∑ k : Fin (n^4), b*y i/n * readSign p (i,k) := by
  unfold Q
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  simp only [Pi.sub_apply,block,unitScale,strength]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  ring

variable [DecidableEq I]

lemma kernel_sum (hb : 0 < b) (hn : 0 < n) (y : I → ℝ) :
    (∑ p : Sample I n, kernel b p y) = smooth b n y := by
  let c : Option (Micro I n) → ℝ := fun o => o.elim 0 fun i => b*y i.1/n
  let F (i : Option (Micro I n)) (u : ℤˣ) := 1/2 * exp (c i * ((u:ℤ):ℝ))
  have he (p : Sample I n) : kernel b p y =
      exp (-strength b n * Q y) * ∏ i, F i (gauge p i) := by
    rw [kernel,exponent_id hb hn,exp_add]
    unfold F
    rw [prod_mul_distrib,← Real.exp_sum,Fintype.sum_option,Fintype.sum_prod_type]
    simp only [gauge,c,Option.elim,zero_mul,zero_add,Units.val_mul,Int.cast_mul,readSign,spin,uniform]
    ring
  simp_rw [he]
  rw [← mul_sum, Fintype.sum_bijective gauge gauge_twice.bijective _
      (fun p : Sample I n => ∏ i, F i (p i)) (fun p => rfl), ← Fintype.prod_sum F]
  have hc (i) : (∑ u, F i u) = cosh (c i) := half_exp _
  simp_rw [hc]
  rw [Fintype.prod_option,Fintype.prod_prod_type]
  simp only [c,Option.elim,cosh_zero,one_mul,prod_const,card_univ,Fintype.card_fin]
  have hp (i : I) : cosh (b*y i/n)^(n^4) = exp ((n:ℝ)^4 * log (cosh (b*y i/n))) := by
    rw [← Nat.cast_pow,Real.exp_nat_mul,exp_log (cosh_pos _)]
  simp_rw [hp]
  rw [← Real.exp_sum, ← exp_add, smooth, Q, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  refine congrArg exp (sum_congr rfl fun i _ => ?_)
  unfold strength blockCost defect
  have : 0 < (n:ℝ) := by positivity
  field_simp
  ring

omit [DecidableEq I] in
lemma kernel_int (hb : 0 < b) (hn : 0 < n) (p : Sample I n) :
    Integrable (kernel b p) := by
  have hi := (qgauss (I := I) (strength b n) (by unfold strength; positivity)).comp_sub_right
    (block b p)
  have he : kernel b p = fun y =>
      (uniform I n * exp (strength b n * Q (block b p))) *
        exp (-strength b n * Q (y-block b p)) := by
    funext y
    rw [kernel,mul_sub,sub_eq_add_neg,exp_add,neg_mul,mul_assoc]
  rw [he]
  exact hi.const_mul _

def coefficient (I : Type) [Fintype I] (b : ℝ) (n : ℕ) :=
  uniform I n * ∫ x : I → ℝ, exp (-strength b n * Q x)

omit [DecidableEq I] in
lemma coefficient_pos (I : Type) [Fintype I] (hb : 0 < b) (hn : 0 < n) :
    0 < coefficient I b n := by
  refine mul_pos (uniform_pos ..) (integral_pos_of_integrable_nonneg_nonzero
    (x := (0 : I → ℝ)) ?_ (qgauss _ (by unfold strength; positivity)) (fun _ => (exp_pos _).le)
      (exp_pos _).ne')
  unfold Q
  fun_prop

omit [DecidableEq I] in
lemma integral_kernel (b : ℝ) (p : Sample I n) :
    (∫ y, kernel b p y) = coefficient I b n * exp (strength b n * Q (block b p)) := by
  have he : kernel b p = fun y =>
      (uniform I n * exp (strength b n * Q (block b p))) *
        exp (-strength b n * Q (y-block b p)) := by
    funext y
    rw [kernel,mul_sub,sub_eq_add_neg,exp_add,neg_mul,mul_assoc]
  rw [he,integral_const_mul,integral_sub_right_eq_self
    (fun x => exp (-strength b n * Q x)), coefficient]
  ring

lemma width_limit (hb : 0 < b) : Tendsto (width b) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hb),?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 0 < (b*n)⁻¹
  positivity

end
end ConformalQFT.Lattice.SpinSharp
