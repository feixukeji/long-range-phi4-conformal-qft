import ConformalPhi4.Region

/-! Region.ex_region 的一致版。依照原证明把具体的轮廓函数放在
几何及权重常数之后选取，允许其中心随 B 移动。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC.UV
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

theorem moving_region {χ₀ : R3 → ℝ} {δ DD Mx : ℝ}
    (H₀ : Prof χ₀ δ DD Mx) {s : SD} (v : VB s) :
    ∃ cM cu β₀ c₁ : ℝ, 0 ≤ cu ∧ 0 < β₀ ∧ 0 < c₁ ∧ ∀ β, β₀ ≤ β → ∀ χ, Prof χ δ DD Mx → ∃ (g : Gm s) (w : V0d v g), GmB g w cM cu ∧ (g.ρ₀ : ℝ) ^ (0.76 : ℝ) < (s.L : ℝ) ^ (g.J + 1) ∧
    c₁ * β ≤ g.ρ₀ ∧ β * DD ≤ g.M ∧ ∀ x, w.V0 x = Vw v.P s.odd (thb χ β) (v.gk 0) (v.μk 0) (v.ck 0) x := by
  have hδ := H₀.δ0; have hD := H₀.D0
  have hMx : 0 ≤ Mx := (H₀.nn 0).trans (H₀.bd 0)
  have hL1 := s.L1
  have hA := A0_nonneg v
  have hg0 := v.g0
  have hgd := v.good 0
  set cV := Mx * (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀) with hcV
  have hcV0 : 0 ≤ cV := by positivity
  set cu := cV + Mx * (2 * v.A₀) with hcu
  refine ⟨4 * DD / δ + (s.L + 8), cu, 4 / δ, δ / 4, by positivity, by positivity, by positivity, fun β hβ χ H => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hβδ : 4 ≤ β * δ := by rwa [div_le_iff₀ hδ] at hβ
  -- 区域的大小
  set r : ℕ := ⌊β * δ / 2⌋₊ with hr
  have r1 : (r : ℝ) ≤ β * δ / 2 := Nat.floor_le (by positivity)
  have r2 : β * δ / 2 < r + 1 := Nat.lt_floor_add_one _
  have r3 : (1 : ℝ) ≤ r := by linarith
  have r4 : δ / 4 * β ≤ r := by linarith
  set M : ℕ := ⌈β * DD⌉₊ + r with hM
  have m1 : β * DD ≤ M := by rw [hM]; push_cast; linarith [Nat.le_ceil (β * DD), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have m2 : (M : ℝ) ≤ β * DD + 1 + r := by rw [hM]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ β * DD)]
  obtain ⟨J, j1, j2⟩ := ex_J hL1 r3
  have hT : (1 : ℝ) ≤ (s.L : ℝ) ^ (J + 1) := one_le_pow₀ hL1.le
  have j3 : (s.L : ℝ) ^ (J + 1) ≤ s.L * r := by rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left j1 (by linarith)
  set Mc : ℕ := ⌈(M : ℝ) + 3 + s.L * r⌉₊ with hMc
  have mc1 : (M : ℝ) + 3 + s.L * r ≤ Mc := Nat.le_ceil _
  have mc2 : (Mc : ℝ) ≤ (M : ℝ) + 4 + s.L * r := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) + 3 + s.L * r)]
  obtain ⟨K, hKT, hKχ⟩ := ex_cof (R := (M : ℝ) + 1) (by positivity) hT
  have hLr : 0 ≤ (s.L : ℝ) * r := by positivity
  let g : Gm s :=
    { J := J
      ρ₀ := (r : ℤ)
      M := M
      Mc := Mc
      hM := by rw [hM]; push_cast; linarith [(Int.natCast_nonneg ⌈β * DD⌉₊)]
      hMc := by have : ((M + 1 : ℕ) : ℝ) ≤ Mc := by push_cast; linarith
                exact_mod_cast this
      K := K
      Rg := (M : ℝ) + 1
      hT := hKT
      hχ := hKχ
      cov := by linarith }
  have hθc := H.thb_cont β
  have hθ0 : ∀ y, 0 ≤ thb χ β y := fun y => H.nn _
  have hθM : ∀ y, thb χ β y ≤ Mx := fun y => H.bd _
  let w : V0d v g :=
    { V0 := fun x => Vw v.P s.odd (thb χ β) (v.gk 0) (v.μk 0) (v.ck 0) x
      V0n := fun x => Vw_nice v.P s.odd hθc hθ0 hθM hg0 hgd x
      V00 := fun x hx hk => by
        have e : v.B.V x = (fsp v.P s.L s.odd).loc x (FSp.cV (v.gk 0) (v.μk 0) (v.ck 0)) := funext fun φ => by rw [v.Veq x φ, hx]
        rw [e]
        refine Vw_one v.P s.odd fun y hy => H.thb_one hβ0 ?_
        have h1 : ‖y‖ ≤ (r : ℝ) / 2 + 1 / 2 := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
          obtain ⟨b1, b2⟩ := hy k
          have b3 : 2 * |((x.pos k : ℤ) : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hk k
          have b4 := abs_le.1 (show |((x.pos k : ℤ) : ℝ)| ≤ (r : ℝ) / 2 by linarith)
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [b4.1, b4.2]
        linarith
      cV := cV
      cV0 := hcV0
      V0lo := fun x φ => Vw_lo v.P s.odd hθc hθ0 hθM hg0 hgd x φ }
  refine ⟨g, w, ⟨?_, ?_, ?_, le_rfl, ?_, ?_⟩, ?_, ?_, m1, fun x => rfl⟩
  · show (1 : ℤ) ≤ (r : ℤ); exact_mod_cast r3
  · show (Mc : ℝ) ≤ (4 * DD / δ + (s.L + 8)) * ((r : ℤ) : ℝ)
    have h1 : β * DD ≤ 4 * DD / δ * r := by
      have : β ≤ 4 / δ * r := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      calc β * DD ≤ 4 / δ * r * DD := mul_le_mul_of_nonneg_right this hD.le
        _ = _ := by ring
    push_cast; linarith
  · show (s.L : ℝ) ^ J ≤ ((r : ℤ) : ℝ); exact_mod_cast j1
  · show cV ≤ cu; rw [hcu]; linarith [mul_nonneg hMx (by positivity : 0 ≤ 2 * v.A₀)]
  · intro x hx φ
    refine (Vw_up v.P s.odd hθc hθ0 hθM hgd hx φ).trans (mul_le_mul_of_nonneg_right ?_ (by linarith [q4_nonneg x φ]))
    rw [hcu]; linarith
  · show (((r : ℤ) : ℝ)) ^ (0.76 : ℝ) < (s.L : ℝ) ^ (J + 1)
    refine lt_of_le_of_lt ?_ j2
    have : ((r : ℤ) : ℝ) = (r : ℝ) := by push_cast; rfl
    rw [this]
    exact (Real.rpow_le_rpow_of_exponent_le r3 (by norm_num : (0.76 : ℝ) ≤ 1)).trans (le_of_eq (Real.rpow_one _))
  · show δ / 4 * β ≤ ((r : ℤ) : ℝ); push_cast; exact r4

end ConformalPhi4.Flow.FC.UV
