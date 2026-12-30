import ConformalPhi4.UV.Cross

/-! 块长比较的同尺度版本。只在两个分块都恰好停下的层上读出质量。
其间至多 k 步只用 B12 的质量界。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {M : NoiseBasis σ}
  {P : Plan N} {Q : Plan M} {D : DCutoff}
  {ε g m C : ℝ} {A : D.Dynamics P ε}

def Through (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :=
  ∀ i ≤ n, A.S.rg.size (A.path g m i) ≤ 1/4

def massCap (P : Plan N) (K : ℝ) : ℕ → ℝ
  | 0 => K
  | i+1 => (P.L:ℝ)^2 * massCap P K i + P.C

lemma cap_mono (P : Plan N) (hc : 0 ≤ P.C) {K : ℝ} (hk : 0 ≤ K) : Monotone (massCap P K) := by
  have hl : 1 ≤ (P.L:ℝ)^2 := one_le_pow₀ P.L1.le
  have h (i) : 0 ≤ massCap P K i := by
    induction i with
    | zero => exact hk
    | succ i ih => exact add_nonneg (mul_nonneg (sq_nonneg _) ih) hc
  exact monotone_nat_of_le_succ fun i =>
    (le_mul_of_one_le_left (h i) hl).trans (le_add_of_nonneg_right hc)

lemma Through.advance {n : ℕ} (h : Through A g m n) (K : ℝ)
    (d j : ℕ) (hj : n = j + d) (hb : |(A.path g m j).2.1| ≤ K * ε^2) :
    |(A.path g m n).2.1| ≤ massCap P K d * ε^2 := by
  subst n
  induction d with
  | zero => exact hb
  | succ d ih =>
    have hi := ih (fun i h' => h i (by omega))
    have hs := A.J.autonomous_bounds A.budget
    have hr := hs.rho_bd (A.path g m (j+d))
      ((h (j+d) (by omega)).trans (by norm_num))
    change _ ≤ P.C * ε^(2:ℝ) at hr
    rw [Real.rpow_two] at hr
    have hl : A.S.rg.lam ≤ (P.L:ℝ)^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le P.L1.le
        (show (3+ε)/2 ≤ 2 by linarith [A.small.half])
    rw [Nat.add_succ,Dynamics.path,Function.iterate_succ_apply']
    change |A.S.rg.lam * (A.path g m (j+d)).2.1 + A.J.flow.rho (A.path g m (j+d))| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ A.S.rg.lam from
      Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (add_le_add (mul_le_mul hl hi (abs_nonneg _) (sq_nonneg _)) hr).trans_eq
      (by rw [massCap]; ring)

def AtMultiples (A : D.Dynamics P ε) (g m K : ℝ) (k : ℕ) :=
  ∀ j, Through A g m (k*j) → |(A.path g m (k*j)).2.1| ≤ K * ε^2

theorem AtMultiples.bound {k : ℕ} (hp : 0 < k) (hC : 0 ≤ C)
    (h : AtMultiples A g m C k) : MassBound A g m (massCap P C k) := by
  intro n hn
  have he : n = k*(n/k) + n%k := (Nat.div_add_mod _ _).symm
  have hi := h (n/k) (fun i h' => hn i (by omega))
  exact (Through.advance hn C _ _ he hi).trans
    (mul_le_mul_of_nonneg_right (cap_mono P A.budget.Cnn hC (Nat.mod_lt n hp).le) (sq_nonneg _))

def AlignedBound (D : DCutoff) (P : Plan N) (Q : Plan M) (k : ℕ) :=
  ∃ K ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ (A : D.Dynamics P ε) (B : D.Dynamics Q ε) m,
      B.Critical (D.center P.L ε) m → AtMultiples A (D.center P.L ε) m K k

theorem AlignedBound.common {k : ℕ} (hk : 0 < k) (hd : ∃ x, D.g x ≠ 0)
    (h : AlignedBound D P Q k) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (A' : D.Dynamics Q ε),
      0 < D.center P.L ε ∧
      ∃ m, A.Critical (D.center P.L ε) m ∧ A'.Critical (D.center P.L ε) m := by
  obtain ⟨C,hC,h⟩ := h
  apply common_of_massBound hd (massCap P C k)
  filter_upwards [h] with ε he A A' m hm
  exact (he A A' m hm).bound hk hC

end
end ConformalPhi4.Flow.FC.UV
