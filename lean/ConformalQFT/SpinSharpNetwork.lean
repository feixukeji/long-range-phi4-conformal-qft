import ConformalQFT.SpinSharpApprox

/-! Exact block-spin Hamiltonian. The diagonal interaction includes
the Curie–Weiss quadratic. Multiplying the whole interaction by
`1+4*(b/n)^2*r^2` adds `2*b^4*r^2` to the limiting diagonal. -/
namespace ConformalQFT.Lattice.SpinSharp
open Finset Real Filter Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℝ} {n : ℕ}

def quad (P : Bonds I) (x : I → ℝ) :=
  ∑ i, ∑ j, P (i,j) * x i * x j

def tilt (P : Bonds I) (b r h t : ℝ) (x : I → ℝ) :=
  (1+4*b^4*t^2*r^2) * quad P x + 2*b^4*r^2 * Q x + h * ∑ i, x i

def atom (P : Bonds I) (b : ℝ) (n : ℕ) : Bonds (Micro I n) :=
  fun e => (P (e.1.1,e.2.1) + if e.1.1 = e.2.1 then strength b n else 0) * (unitScale b n)^2

def network (P : Bonds I) (b r h : ℝ) (n : ℕ) :=
  net (fun e => (1+4*(b/n)^2*r^2) * atom P b n e) (unitScale b n*h)

def avg (P : Bonds I) (b r h : ℝ) (n : ℕ) (f : (I → ℝ) → ℝ) :=
  total (network P b r h n) univ (fun p => f (block b p)) / Z (network P b r h n) univ

omit [Fintype I] [DecidableEq I] in
lemma signs_mul {V : Type} (p : Config (Option V)) (u v : V) :
    readSign p u * readSign p v = spin p (some u) * spin p (some v) := by
  rw [readSign, readSign, mul_mul_mul_comm,spin_sq,mul_one]

omit [Fintype I] in
private lemma block_pair (P : Bonds I) (b : ℝ) (p : Sample I n) (i j : I) :
    (∑ k : Fin (n^4), ∑ l : Fin (n^4), atom P b n ((i,k),(j,l)) *
      edge p (some (i,k),some (j,l))) =
      (P (i,j) + if i=j then strength b n else 0) * block b p i * block b p j := by
  simp only [atom, edge, ← signs_mul, block]
  have he (a d S T : ℝ) : a * (d * S) * (d * T) = a * d^2 * (S * T) := by ring
  rw [he,sum_mul_sum]
  simp only [mul_sum]

private lemma atom_sum (P : Bonds I) (b : ℝ) (p : Sample I n) :
    (∑ u : Micro I n, ∑ v : Micro I n, atom P b n (u,v) * edge p (some u,some v)) =
      quad P (block b p) + strength b n * Q (block b p) := by
  simp only [Fintype.sum_prod_type]
  unfold quad Q
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [block_pair]
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  ring

lemma network_wt (P : Bonds I) (b : ℝ) (hn : 0 < n) (r h : ℝ) (p : Sample I n) :
    wt (network P b r h n) univ p =
      exp (strength b n * Q (block b p)) * exp (tilt P b r h (width b n) (block b p)) := by
  rw [wt,← exp_sum,← exp_add,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [network,Fintype.sum_option,net,zero_mul,sum_const_zero,zero_add,sum_add_distrib]
  have hh : (∑ u : Micro I n, unitScale b n*h * edge p (some u,none)) =
      h * ∑ i, block b p i := by
    simp only [Fintype.sum_prod_type,block,readSign,edge,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [hh]
  have hp : (∑ u : Micro I n, ∑ v : Micro I n,
      (1+4*(b/n)^2*r^2) * atom P b n (u,v) * edge p (some u,some v)) =
      (1+4*(b/n)^2*r^2) * (quad P (block b p) + strength b n * Q (block b p)) := by
    rw [← atom_sum]
    simp only [mul_sum,mul_assoc]
  rw [hp]
  congr 1
  unfold tilt strength width
  have : 0 < (n:ℝ) := by positivity
  field_simp
  ring

lemma avg_ratio (P : Bonds I) (hb : 0 < b) (hn : 0 < n) (r h : ℝ) (f : (I → ℝ) → ℝ) :
    avg P b r h n f =
      discrete b n (fun x => exp (tilt P b r h (width b n) x) * f x) /
      discrete b n (fun x => exp (tilt P b r h (width b n) x)) := by
  unfold discrete avg total Z
  rw [mul_div_mul_left _ _ (coefficient_pos I hb hn).ne']
  simp only [network_wt P b hn,mul_assoc]

omit [Fintype I] in
lemma network_initial (P : Bonds I) (b : ℝ) (n : ℕ) :
    network P b 0 0 n = net (atom P b n) 0 := by simp [network]

omit [Fintype I] in
lemma network_end (P : Bonds I) (b r δ : ℝ) (n : ℕ) :
    network P b r (δ*(r+r^3)) n = curve (atom P b n) (b/n) (unitScale b n*δ) r := by
  simp only [network,curve,mul_assoc]

lemma atom_eventually (P : Bonds I) (hb : 0 < b) (hP : ∀ i j, i ≠ j → 0 ≤ P (i,j)) :
    ∀ᶠ n : ℕ in atTop, ∀ e, 0 ≤ atom P b n e := by
  have ht : Tendsto (strength b) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2) ((tendsto_pow_atTop
      (by norm_num : (2:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb))
  have he : ∀ᶠ n in atTop, ∀ i : I, -P (i,i) ≤ strength b n :=
    eventually_all.mpr fun i => ht.eventually (eventually_ge_atTop _)
  filter_upwards [he] with n hn e
  refine mul_nonneg ?_ (sq_nonneg _)
  split
  next h => rw [h,add_comm]; exact neg_le_iff_add_nonneg.mp (hn _)
  next h => rw [add_zero]; exact hP _ _ h

end
end ConformalQFT.Lattice.SpinSharp
