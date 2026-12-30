/-
引理 15.9(b)，第三部分：新的场 `Φ' = aΦ + bΦ^G + Er` 在层 `≥ 1` 的终块上仍然正则。
-/
import ConformalPhi4.CompetBd2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

namespace Cpt

variable {A : Alg} {T : A.Sta} {X : Cpt A T}

open Classical in
section

/-- 竞争者的场。 -/
noncomputable def Phi' (X : Cpt A T) (S : Strat A.C) (σ : A.C → Yc) : Sm := ml X.a (X.Phi S σ) + ml X.b (X.PhiG S σ) + X.Er S σ

variable {N : ℕ} {w ϱ Ce : ℝ} {bQ : Blk → ℝ} (O : X.Ok N w ϱ Ce bQ)
variable {S : Strat A.C} (hS : S.nxt = A.nxt) {σ : A.C → Yc} {Q : Blk} (hQ : Fin' (Ωf S σ) A.L Q) (hk : 1 ≤ Q.lev)

include O in
lemma Ok.a_le (x : E3) : |(X.a : E3 → ℝ) x| ≤ 1 := by
  have := O.a_bd [] (by simp) x (mem_univ _); simpa using this

include O in
lemma Ok.b_le (x : E3) : |(X.b : E3 → ℝ) x| ≤ 1 := by
  have := O.b_bd [] (by simp) x (mem_univ _); simpa using this

/-- 新场的常数。 -/
noncomputable def CNw (n1 Ce : ℝ) (L N : ℕ) : ℝ := CΦ L N + 3 * 2 ^ N + CG L N * 2 ^ N + CR n1 Ce L N

/-- 终块上的几何型的界。 -/
lemma bdd_of {f : Sm} {P : Blk} {M u : ℝ} (hu : 0 < u) (h : ∀ l : List (Fin 3), l.length ≤ N → ∀ x ∈ Cq A.L P, |(pw l f : E3 → ℝ) x| ≤ M * u ^ (-(X.D.Δ + l.length))) :
    Bdd (Cq A.L P) N (M * u ^ (-X.D.Δ)) u⁻¹ f := fun l hl x hx => by
  refine (h l hl x hx).trans (le_of_eq ?_)
  rw [neg_add, Real.rpow_add hu, Real.rpow_neg hu.le (l.length : ℝ), Real.rpow_natCast, inv_pow]; ring

lemma CG_le_CR (h1 : 1 ≤ n1 X.D.ρ) (h2 : 1 ≤ Ce) : 0 ≤ CR (n1 X.D.ρ) Ce A.L N := by
  have := CG_pos (A := A) (N := N); have := Lpos (A := A)
  unfold CR; positivity

include hS hQ hk O in
/-- **新的场在终块上正则。** `A₀` 是原来的场的大小（以 `u^{-Δ}` 计）。 -/
theorem Ok.new_big (hN : 1 ≤ N) {A₀ : ℝ} (hA0 : CΦ A.L N * ϱ ≤ A₀)
    (hA : ∀ x ∈ Cq A.L Q, |(X.Phi S σ : E3 → ℝ) x| ≤ A₀ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ)) (hw : A₀ * (A.L : ℝ) ^ A.J ≤ w)
    {l : List (Fin 3)} (hl : l.length ≤ N) (hl1 : 1 ≤ l.length) {x : E3} (hx : x ∈ Cq A.L Q) :
    |(pw l (X.Phi' S σ) : E3 → ℝ) x| ≤ CNw (n1 X.D.ρ) Ce A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) := by
  have hL := Lpos (A := A)
  have hϱ := O.ϱ1
  have hw0 := O.w0
  have hu : (0 : ℝ) < (A.L : ℝ) ^ Q.lev := by positivity
  have hJ : Q.lev ≤ A.J := Om_le A.odd.pos hk hQ.1
  have hC := CΦ_pos (A := A) (N := N)
  have hG := CG_pos (A := A) (N := N)
  have hA00 : 0 < A₀ := lt_of_lt_of_le (by positivity) hA0
  set u : ℝ := (A.L : ℝ) ^ Q.lev with hu'
  have huw : u ≤ w := (pow_up (by omega)).trans O.w1
  have hwu : w⁻¹ ≤ u⁻¹ := inv_anti₀ hu huw
  have hAw : A₀ * u ≤ w := (mul_le_mul_of_nonneg_left (pow_up hJ) hA00.le).trans hw
  set z : E3 := ct A.L Q with hz
  -- `aΦ = a_z Φ - (a_z - a) Φ`
  have e1 : ml X.a (X.Phi S σ) = (X.a : E3 → ℝ) z • X.Phi S σ - ml ((X.a : E3 → ℝ) z • one1 - X.a) (X.Phi S σ) := by
    ext y
    show (X.a : E3 → ℝ) y * _ = (X.a : E3 → ℝ) z * _ - ((X.a : E3 → ℝ) z * 1 - (X.a : E3 → ℝ) y) * _
    ring
  have b1 : Bdd (Cq A.L Q) N (A₀ * u ^ (-X.D.Δ)) u⁻¹ (X.Phi S σ) := bdd_of hu fun l hl y hy => by
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      simpa using hA y hy
    · exact (O.Phi_big hS hQ hk hl h0 hy).trans (mul_le_mul_of_nonneg_right hA0 (by positivity))
  have b2 := osc_bdd (d := u) (n := N) hw0 hu huw le_rfl hN (O.a_bd.mono subset_rfl (by omega) le_rfl zero_le_one (inv_nonneg.2 hw0.le) le_rfl) z
    (U := Cq A.L Q) fun y hy => Cq_diam (ct_Cq Q) hy
  have b3 := Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) b2 b1 l hl x hx
  have b4 : Bdd (Cq A.L Q) N (CG A.L N * ϱ * u ^ (-X.D.Δ)) u⁻¹ (X.PhiG S σ) := bdd_of hu fun l hl y hy => O.PhiG_big hS hQ hk hl hy
  have b5 := Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity)
    (O.b_bd.mono (subset_univ (Cq A.L Q)) (by omega) le_rfl zero_le_one (inv_nonneg.2 hw0.le) hwu) b4 l hl x hx
  have b6 := O.Er_big hS hQ hk hl hx
  have b7 := O.Phi_big hS hQ hk hl hl1 hx
  have h2 := lam_pow hu one_le_two hl X.D.Δ
  set V := u ^ (-(X.D.Δ + l.length)) with hV
  have hV0 : 0 ≤ V := by positivity
  rw [← two_mul] at b3 b5
  have c1 : |(pw l (ml X.a (X.Phi S σ)) : E3 → ℝ) x| ≤ CΦ A.L N * ϱ * V + 3 * 2 ^ N * V := by
    rw [e1, map_sub, map_smul]
    show |(X.a : E3 → ℝ) z * (pw l (X.Phi S σ) : E3 → ℝ) x - (pw l _ : E3 → ℝ) x| ≤ _
    refine (abs_sub _ _).trans (add_le_add ?_ (b3.trans ?_))
    · rw [abs_mul]
      calc _ ≤ 1 * |(pw l (X.Phi S σ) : E3 → ℝ) x| := mul_le_mul_of_nonneg_right (O.a_le z) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact b7
    · have h3 : u / w * A₀ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hw0]; linarith
      calc _ = 3 * (u / w * A₀) * (u ^ (-X.D.Δ) * (2 * u⁻¹) ^ l.length) := by ring
        _ ≤ 3 * 1 * (2 ^ N * V) := by gcongr
        _ = _ := by ring
  have c2 : |(pw l (ml X.b (X.PhiG S σ)) : E3 → ℝ) x| ≤ CG A.L N * 2 ^ N * ϱ * V := by
    refine b5.trans ?_
    calc _ = CG A.L N * ϱ * (u ^ (-X.D.Δ) * (2 * u⁻¹) ^ l.length) := by ring
      _ ≤ CG A.L N * ϱ * (2 ^ N * V) := by gcongr
      _ = _ := by ring
  rw [Phi', map_add, map_add]
  show |(pw l _ : E3 → ℝ) x + (pw l _ : E3 → ℝ) x + (pw l _ : E3 → ℝ) x| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add c1 c2)) b6).trans ?_)
  have h4 : 3 * 2 ^ N * V ≤ 3 * 2 ^ N * ϱ * V := by
    have : 3 * 2 ^ N * V * 1 ≤ 3 * 2 ^ N * V * ϱ := mul_le_mul_of_nonneg_left hϱ (by positivity)
    linarith
  unfold CNw
  calc _ ≤ CΦ A.L N * ϱ * V + 3 * 2 ^ N * ϱ * V + CG A.L N * 2 ^ N * ϱ * V + CR (n1 X.D.ρ) Ce A.L N * ϱ * V := by linarith
    _ = _ := by ring

include hS hQ hk O in
/-- 新的场的大小。 -/
theorem Ok.new_sup {x : E3} (hx : x ∈ Cq A.L Q) :
    |(X.Phi' S σ : E3 → ℝ) x| ≤ |(X.a : E3 → ℝ) x| * |(X.Phi S σ : E3 → ℝ) x| + (CG A.L N + CR (n1 X.D.ρ) Ce A.L N) * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
  have h1 := O.PhiG_big hS hQ hk (l := []) (by simp) hx
  have h2 := O.Er_big hS hQ hk (l := []) (by simp) hx
  rw [List.length_nil, Nat.cast_zero, add_zero] at h1 h2
  show |(X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x + (X.b : E3 → ℝ) x * (X.PhiG S σ : E3 → ℝ) x + (X.Er S σ : E3 → ℝ) x| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h2).trans ?_)
  rw [abs_mul, abs_mul]
  have h3 : |(X.b : E3 → ℝ) x| * |(X.PhiG S σ : E3 → ℝ) x| ≤ 1 * |(X.PhiG S σ : E3 → ℝ) x| := mul_le_mul_of_nonneg_right (O.b_le x) (abs_nonneg _)
  have h1' : |(X.PhiG S σ : E3 → ℝ) x| ≤ CG A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := h1
  have : (CG A.L N + CR (n1 X.D.ρ) Ce A.L N) * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) = CG A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) +
    CR (n1 X.D.ρ) Ce A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by ring
  rw [this]; linarith

end

end Cpt

end FC

end Flow

end ConformalPhi4
