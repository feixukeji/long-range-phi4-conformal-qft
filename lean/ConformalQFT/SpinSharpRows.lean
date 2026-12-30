import ConformalQFT.SpinSharpNetwork

/-! Exact magnetization and row-sum identities. The symmetry of the
signs within each block is only needed at the upper endpoint. -/
namespace ConformalQFT.Lattice.SpinSharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {b R δ : ℝ}

private def permute (e : Equiv.Perm (Fin (n^4))) (p : Sample I n) : Sample I n
  | none => p none
  | some (i,k) => p (some (i,e k))

omit [Fintype I] [DecidableEq I] in
private lemma permute_block (b : ℝ) (e : Equiv.Perm (Fin (n^4))) (p : Sample I n) :
    block b (permute e p) = block b p := by
  funext i
  exact congrArg (unitScale b n * ·) (Equiv.sum_comp e (fun k => readSign p (i,k)))

private lemma micro_eq (P : Bonds I) (b r h : ℝ) (hn : 0 < n) (i : I) (k l : Fin (n^4)) :
    corr (network P b r h n) univ (some (i,k)) none =
      corr (network P b r h n) univ (some (i,l)) none := by
  let e := Equiv.swap k l
  have hi : Function.Involutive (permute (I := I) e) := by
    intro p
    funext o
    rcases o with _|⟨j,a⟩
    · rfl
    change p (some (j,e (e a))) = _
    rw [show e (e a) = a from Equiv.swap_apply_self k l a]
  unfold corr
  congr 1
  refine Fintype.sum_bijective _ hi.bijective _ _ fun p => ?_
  simp only [network_wt P b hn,permute_block,spin,permute,e,Equiv.swap_apply_right]

lemma avg_coord (P : Bonds I) (hb : 0 < b) (hn : 0 < n) (r h : ℝ) (i : I) (k : Fin (n^4)) :
    b/n * avg P b r h n (fun x => x i) = corr (network P b r h n) univ (some (i,k)) none := by
  let J := network P b r h n
  have he : avg P b r h n (fun x => x i) =
      unitScale b n * ∑ l : Fin (n^4), corr J univ (some (i,l)) none := by
    unfold avg corr total
    rw [← sum_div, ← mul_div_assoc, sum_comm (s := univ (α := Fin (n^4))), mul_sum]
    refine congrArg (· / Z J univ) (sum_congr rfl fun p _ => ?_)
    simp only [block,readSign,← mul_sum,J]
    ring
  rw [he]
  have hl (l : Fin (n^4)) : corr J univ (some (i,l)) none =
      corr J univ (some (i,k)) none := micro_eq P b r h hn i l k
  simp_rw [hl]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  unfold unitScale J
  have : 0 < (n:ℝ) := by positivity
  field_simp

private lemma avg_pair (P : Bonds I) (b : ℝ) (n : ℕ) (i j : I) :
    avg P b 0 0 n (fun x => x i * x j) =
      unitScale b n ^ 2 * ∑ k : Fin (n^4), ∑ l : Fin (n^4),
        corr (net (atom P b n) 0) univ (some (i,k)) (some (j,l)) := by
  let J := net (atom P b n) 0
  unfold avg
  rw [network_initial]
  unfold corr total
  simp only [← sum_div,← mul_div_assoc]
  rw [sum_comm (s := univ (α := Fin (n^4))) (t := univ (α := Fin (n^4)))]
  have he (l : Fin (n^4)) :
      (∑ k : Fin (n^4), ∑ p, wt J univ p * (spin p (some (i,k)) * spin p (some (j,l)))) =
        ∑ p, ∑ k : Fin (n^4), wt J univ p * (spin p (some (i,k)) * spin p (some (j,l))) :=
    sum_comm
  unfold J at he
  simp_rw [he]
  rw [sum_comm (s := univ (α := Fin (n^4))),mul_sum]
  refine congrArg (· / Z J univ) (sum_congr rfl fun p _ => ?_)
  simp only [block,← signs_mul,← mul_sum,← sum_mul]
  ring

lemma row_bound (P : Bonds I) (hb : 0 < b) (hn : 0 < n)
    (hP : ∀ e, 0 ≤ atom P b n e) (ha : b/n ≤ 1/2)
    (hR : R ∈ Set.Ioc (0:ℝ) 1) (hδ : 0 < δ)
    (hend : ∀ i : I, avg P b R (δ*(R+R^3)) n (fun x => x i) < R) (i : I) :
    δ * (∑ j : I, avg P b 0 0 n (fun x => x i * x j)) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : 0 < unitScale b n := by unfold unitScale; positivity
  have hu (u : Micro I n) :
      corr (curve (atom P b n) (b/n) (unitScale b n*δ) R) univ (some u) none < b/n * R := by
    rw [← network_end, ← avg_coord P hb hn R _ u.1 u.2]
    exact mul_lt_mul_of_pos_left (hend u.1) (by positivity)
  have hx (k : Fin (n^4)) := curve_bound hP (by positivity) ha (mul_pos hd hδ).le hR hu (i,k)
  have h := sum_le_sum (s := univ) fun k _ => hx k
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at h
  simp only [Fintype.sum_prod_type] at h
  simp_rw [avg_pair]
  rw [← mul_sum,sum_comm (s := univ (α := I))]
  have he : unitScale b n * ((n:ℝ)^4 * (b/n)) = 1 := by unfold unitScale; field_simp
  rw [← he]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h hd.le)

end
end ConformalQFT.Lattice.SpinSharp
