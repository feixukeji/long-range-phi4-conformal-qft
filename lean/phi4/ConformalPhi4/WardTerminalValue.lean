import ConformalPhi4.WardTerminalOrbit

/-! 引理 9.6 的单洞界和双洞截断关联，固定层号与体积上的一致估计。 -/

open Finset Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Step Bulk GasLog Jet ConformalPhi4.Lattice Classical
noncomputable section
attribute [local irreducible] Dg

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

theorem Orbit.V_zero (O : Orbit P e) (x : Blk) : |O.bulk.V x 0| ≤ P.coeff*e := by
  change |O.fineV x.lev x 0| ≤ _
  rw [fineV,O.loc_norm rfl,map_zero]
  simpa [wc] using (O.good x.lev).c0

theorem Plan.hole_small (P : Plan N) :
    ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e) (Om : ℕ → Finset (Fin 3 → ℤ))
      (i : ℕ), Levels P.L Om → ∀ X ⊆ tl P.L Om i,
      let r := O.bulk.holeRatio Om O.bulk.V i X 0
      0 < r ∧ |Real.log r| ≤ X.card * (C * e^(1/4:ℝ)) := by
  obtain ⟨B,W,r,K,hk,hr,hD,h⟩ := P.terminal_parameters
  refine ⟨P.coeff + 6*K,add_pos P.coeff_pos (by positivity),?_⟩
  filter_upwards [h] with e he
  obtain ⟨hA,hR,hEnd,M,a,hs⟩ := he
  intro O Om i hl X hx
  have he₀ := O.S.sm.range.1
  have he₁ : e ≤ 1 := O.S.sm.range.2.trans (by norm_num)
  have hc : e ≤ e^(1/4:ℝ) := by
    conv_lhs => rw [← Real.rpow_one e]
    exact Real.rpow_le_rpow_of_exponent_ge he₀ he₁ (by norm_num)
  have hH := hypR O.isFlow (O.est hA) hR hl hs hEnd O.bulk.nice_V subset_rfl
    (O.reg_zero B (tl P.L Om i)) (f := 0) (fun x _ => by rw [map_zero]; exact zero_le_one)
  simp only [smul_zero,add_zero] at hH
  let S := tl P.L Om i
  let U := nbr (Tch P.L) S X
  let z := fun Y => O.bulk.zz Om O.bulk.V i Y 0
  have hp : ∀ A ⊆ S, 0 < Xi (Tch P.L) z A := fun A hA => Xi_pos
    (a := fun Y _ => z Y) hH A hA
  obtain ⟨hpos,heq⟩ := log_holeRatio (B := O.bulk) (V0 := O.bulk.V) hl hx hp
  have hjet := (crossLog_decay (a := fun Y _ => z Y) hH (fun Z hn _ => zz_zero hl hn _)
    hEnd.β_nonneg hD U U (d := 0) (fun _ _ => Nat.zero_le _)).2
  have h₁ := (Jet.norm_le_J _ _).trans hjet
  simp only [Complex.norm_real,Real.norm_eq_abs,crossLog,union_idempotent,add_sub_cancel_right,
    pow_zero,div_one] at h₁
  have hcard : (U.card:ℝ) ≤ ↑(2 * Dg P.L) * X.card := by
    exact_mod_cast card_nbr (T := Tch P.L) (Λ := tl P.L Om i) (D := 2 * Dg P.L)
      (fun x hx => deg_tl hl i hx) hx
  have h₂ : |holeLog (Tch P.L) S z U| ≤ X.card * (6 * (K * e^(1/4:ℝ))) := by
    refine (h₁.trans (mul_le_mul_of_nonneg_right hcard (by positivity))).trans ?_
    have hb := mul_le_mul_of_nonneg_right hD
      (show 0 ≤ X.card * (6 * (K * e^(1/4:ℝ))) by positivity)
    linarith only [hb]
  refine ⟨hpos,?_⟩
  rw [heq]
  have h₃ : |∑ x ∈ X, O.bulk.Vv O.bulk.V x 0| ≤ X.card * (P.coeff * e^(1/4:ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => P.coeff * e^(1/4:ℝ)) fun x _ => ?_).trans_eq ?_
    · have h₄ := (O.V_zero x).trans (mul_le_mul_of_nonneg_left hc P.coeff_pos.le)
      simp only [Vv,ite_self]; exact h₄
    · rw [sum_const,nsmul_eq_mul]
  exact (abs_sub _ _).trans ((add_le_add h₃ h₂).trans_eq (by ring))

theorem exp_close {x y u : ℝ} {n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ha : Real.log x ≤ n * (Real.log 2/2)) (hb : Real.log y ≤ n * (Real.log 2/2))
    (h : |Real.log x - Real.log y| ≤ n * u) (hu : 0 ≤ u) :
    |x-y| ≤ 2^n * (2 / Real.log 2) * u := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  let t := (n:ℝ) * (Real.log 2/2)
  have he : |x-y| ≤ Real.exp t * |Real.log x - Real.log y| := by
    have h' := cexp_sub_le (a := (Real.log x : ℂ)) (b := (Real.log y : ℂ)) (r := t) ha hb
    rw [← Complex.ofReal_exp,← Complex.ofReal_exp,Real.exp_log hx,Real.exp_log hy,
      ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs] at h'
    exact h'
  have hn : (n:ℝ) ≤ Real.exp t * (2 / Real.log 2) := by
    have h₀ : t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ 2 / Real.log 2))
    unfold t; field_simp
  have hee : Real.exp t * Real.exp t = 2^n := by
    rw [← Real.exp_add,show t+t = (n:ℝ)*Real.log 2 by unfold t; ring,
      Real.exp_nat_mul,Real.exp_log zero_lt_two]
  refine he.trans ((mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right hn hu)) (Real.exp_pos _).le).trans_eq ?_)
  rw [← hee]; ring

/-- 引理 9.6 的有限体积部分，V₀ 取轨道的裸势。 -/
theorem Plan.hole_bounds (P : Plan N) :
    ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e) (Om : ℕ → Finset (Fin 3 → ℤ))
      (i : ℕ), Levels P.L Om →
      let r := fun X => O.bulk.holeRatio Om O.bulk.V i X 0
      (∀ X ⊆ tl P.L Om i, 0 < r X ∧ r X ≤ 2^X.card ∧ |r X - 1| ≤ 2^X.card * (C * e^(1/4:ℝ))) ∧
      ∀ X ⊆ tl P.L Om i, ∀ Y ⊆ tl P.L Om i, Disjoint X Y →
      ∀ d : ℕ, (∀ Z ∈ bridges (Tch P.L) (tl P.L Om i) (nbr (Tch P.L) (tl P.L Om i) X)
        (nbr (Tch P.L) (tl P.L Om i) Y), d ≤ 2*Z.card) →
      |r (X∪Y) - r X * r Y| ≤ 2^(X.card + Y.card) * (C * e^(1/4:ℝ)) / 2^d := by
  obtain ⟨K,hk,h₁⟩ := P.hole_small
  obtain ⟨K',hk',h₂⟩ := P.terminal_cross
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  let C := 2 / Real.log 2 * max K K'
  have hmax : 0 < max K K' := hk.trans_le (le_max_left _ _)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [h₁,h₂,ev_pow (2*K/Real.log 2) (1/4) (by norm_num),
      self_mem_nhdsWithin] with e hH hjet he he₀
  change 0 < e at he₀
  rw [div_mul_eq_mul_div,div_le_one hl] at he
  intro O Om i h r
  have hp (X) (hx : X ⊆ tl P.L Om i) : 0 < r X := (hH O Om i h X hx).1
  have hu (X) (hx : X ⊆ tl P.L Om i) : Real.log (r X) ≤ X.card * (Real.log 2/2) :=
    (le_abs_self _).trans (((hH O Om i h X hx).2).trans
      (mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)))
  constructor
  · intro X hx
    refine ⟨hp X hx,?_,?_⟩
    · rw [← Real.log_le_log_iff (hp X hx) (by positivity), Real.log_pow]
      exact (hu X hx).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have ho : Real.log 1 ≤ X.card * (Real.log 2/2) := by rw [Real.log_one]; positivity
      refine (exp_close (hp X hx) one_pos (hu X hx) ho
        (u := K*e^(1/4:ℝ)) (by rw [Real.log_one,sub_zero]; exact (hH O Om i h X hx).2)
        (by positivity)).trans ?_
      unfold C
      rw [mul_assoc, mul_assoc (2/Real.log 2)]
      gcongr
      exact le_max_left _ _
  · intro X hx Y hy hd d hs
    have hc := (hjet O Om O.bulk.V i 0 h O.bulk.nice_V
      (fun x _ => by rw [map_zero]; exact zero_le_one) X hx Y hy hd d hs).2
    have hc' := (Jet.norm_le_J _ _).trans hc
    simp only [smul_zero,Complex.norm_real,Real.norm_eq_abs] at hc'
    have h₃ : Real.log (r (X∪Y)) ≤ ↑(X.card + Y.card) * (Real.log 2/2) := by
      rw [← card_union_of_disjoint hd]
      exact hu _ (union_subset hx hy)
    have h₄ : Real.log (r X * r Y) ≤ ↑(X.card + Y.card) * (Real.log 2/2) := by
      rw [Real.log_mul (hp X hx).ne' (hp Y hy).ne',Nat.cast_add,add_mul]
      exact add_le_add (hu X hx) (hu Y hy)
    have h₅ : |Real.log (r (X∪Y)) - Real.log (r X*r Y)| ≤
        ↑(X.card + Y.card) * (K' * e^(1/4:ℝ) / 2^d) := by
      rw [Real.log_mul (hp X hx).ne' (hp Y hy).ne',← sub_sub,← mul_div_assoc]
      exact hc'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simp) (by positivity)) (by positivity))
    refine (exp_close (hp _ (union_subset hx hy)) (mul_pos (hp X hx) (hp Y hy)) h₃ h₄ h₅
      (by positivity)).trans ?_
    unfold C
    rw [← mul_div_assoc,mul_assoc,mul_assoc (2/Real.log 2)]
    gcongr
    exact le_max_right _ _

end
end ConformalPhi4.BMS
