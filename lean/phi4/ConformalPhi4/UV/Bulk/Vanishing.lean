import ConformalPhi4.UV.Tracks

/-! 引理 14.3(b) 只需误差趋于零。这一版本让聚合物大小的截断
在深度之前选定，不要求对无限和有定量的收敛速度。 -/
open Filter Topology Set
namespace ConformalPhi4.BMS
open CriticalOrbit NonAuto
set_option maxHeartbeats 1400000
variable {𝓡 𝓦 : Type*} [NormedAddCommGroup 𝓡] [NormedSpace ℝ 𝓡] [NormedAddCommGroup 𝓦]
  [NormedSpace ℝ 𝓦] {L ε cw : ℝ}

theorem nonauto_vanishing {Fu : FlowMap 𝓡 𝓦} {K₀' CL' : ℝ} (hFu : B1314 Fu L ε K₀' CL' cw) (hs' : Small L ε K₀' CL')
    (hL : (65536 : ℝ) ≤ L) {u uc : ℕ → State 𝓡 𝓦} (hu : ∀ k, boxNorm ε cw (u k) ≤ 1 / 4)
    (huc : ∀ k, boxNorm ε cw (uc k) ≤ 1 / 4) (huce : ∀ k, uc (k + 1) = Fu.f (uc k))
    (he : Tendsto (fun k => boxNorm ε cw (u (k + 1) - Fu.f (u k))) atTop (𝓝 0)) :
    Tendsto (fun k => boxNorm ε cw (u k - uc k)) atTop (𝓝 0) := by
  have hB := hFu.bounds hL hs'
  have hlip := flowLip hB
  have hε := hs'.pos
  have hc := hB.c_pos
  have ha := hB.a_pos
  have hb := hB.b_pos
  have hd0 := hB.d_pos
  set a := ε ^ (3 / 2 : ℝ) with ha'
  set b := ε ^ (2 - 1 / 64 : ℝ) with hb'
  set d := ε ^ (11 / 4 - 1 / 64 : ℝ) with hd'
  have hto := toState_ofState (𝓡 := 𝓡) (𝓦 := 𝓦) ha.ne' hb.ne' hd0.ne' hc.ne'
  have hof := ofState_toState (𝓡 := 𝓡) (𝓦 := 𝓦) ha.ne' hb.ne' hd0.ne' hc.ne'
  have hmem : ∀ v : State 𝓡 𝓦, boxNorm ε cw v ≤ 1 / 4 → ofState a b d cw v ∈ box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) :=
    fun v hv => by rw [mem_box' ha hb hd0 hc, hto]; exact hv
  have hstep : ∀ v : State 𝓡 𝓦, step Fu.lam (rho' Fu a b d cw) (U' Fu a b d cw) (ofState a b d cw v) =
      ofState a b d cw (Fu.f v) := fun v => by
    rw [← hof (step Fu.lam (rho' Fu a b d cw) (U' Fu a b d cw) (ofState a b d cw v)), toState_step' ha hb hd0 hc, hto]
  have hsub : ∀ v v' : State 𝓡 𝓦, ‖ofState a b d cw v - ofState a b d cw v'‖ = boxNorm ε cw (v - v') := fun v v' => by
    have h1 : ofState a b d cw v - ofState a b d cw v' = ofState a b d cw (v - v') := by
      simp only [ofState, Prod.fst_sub, Prod.snd_sub, sub_div, smul_sub, Prod.mk_sub_mk]
    rw [h1, norm_ofState hd0 hc]; rfl
  have hη : 0 ≤ K₀' * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ) ∨ K₀' < 0 := by
    rcases lt_or_ge K₀' 0 with h | h
    · exact Or.inr h
    · left; positivity
  have key := NonAuto.tendsto_critical (η := max (K₀' * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ)) 0) (ρ := 1 + ε)
    (e := fun k => boxNorm ε cw (u (k + 1) - Fu.f (u k))) (lam := Fu.lam) (r := 1 / 4) (r' := 1 / 4)
    (ρh := rho' Fu a b d cw) (Uh := U' Fu a b d cw) (κ := 1 - ε)
    ⟨hlip.κ_nonneg, hlip.κ_le, hlip.ρ_gt, by
      rcases max_cases (K₀' * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ)) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact hlip.gap
      · rw [hFu.lam_eq, add_zero]
        have : L ≤ L ^ ((3 + ε) / 2) := by
          calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        linarith [hs'.half], hlip.U_lip, fun z hz z' hz' => (hlip.rho_lip z hz z' hz').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    (by linarith) (le_max_right _ _) (a := fun k => ofState a b d cw (uc k)) (b := fun k => ofState a b d cw (u k))
    (fun k => hmem _ (huc k)) (fun k => hmem _ (hu k)) (fun k => by rw [hstep, huce])
    (fun k => by rw [hstep, hsub]) he
  simpa only [hsub] using key

end ConformalPhi4.BMS

open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling
noncomputable section
set_option maxHeartbeats 1600000

def upto (n : ℕ) (u : Finset Blk → ℝ≥0∞) (X : Finset Blk) :=
  if X.card ≤ n then u X else 0

def LocalSmall (L : ℕ) (u : ℕ → Finset Blk → ℝ≥0∞) :=
  ∀ n : ℕ, ∀ δ > (0:ℝ), ∀ᶠ k in atTop,
    polymerNorm L 1 0 (upto n (u k)) ≤ ENNReal.ofReal δ

lemma envelope {L : ℕ} {u v : Finset Blk → ℝ≥0∞} (n : ℕ)
    (h : ∀ X, IsPoly L 1 X → n < X.card → u X ≤ v X) :
    polymerNorm L 1 0 u ≤ polymerNorm L 1 0 (upto n u) +
      ENNReal.ofReal ((2:ℝ)^n)⁻¹ * polymerNorm L 1 10 v := by
  let F (X : Finset Blk) := ENNReal.ofReal ((2:ℝ)^n)⁻¹ *
    (ENNReal.ofReal ((2:ℝ)^(10*(X.card:ℝ))) * v X)
  have he : polymerNorm L 1 0 F =
      ENNReal.ofReal ((2:ℝ)^n)⁻¹ * polymerNorm L 1 10 v := by
    unfold polymerNorm
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun X => ?_
    unfold polymerWeight F
    rw [zero_mul,Real.rpow_zero,one_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(10*(X.val.card:ℝ)))]
    ac_rfl
  rw [← he]
  refine le_trans (polymerNorm_mono_poly fun X hx => ?_)
    (polymerNorm_add_le _ _ _ _ _)
  rw [Pi.add_apply,upto]
  split
  · exact le_self_add
  next hn =>
    unfold F
    rw [zero_add,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine (h X hx (lt_of_not_ge hn)).trans (le_mul_of_one_le_left' ?_)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div,one_le_div (by positivity : 0 < (2:ℝ)^n),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (n:ℝ) ≤ X.card := by exact_mod_cast (lt_of_not_ge hn).le
    linarith

lemma LocalSmall.small {L : ℕ} {u v : ℕ → Finset Blk → ℝ≥0∞} (h : LocalSmall L u)
    (hv : ∀ᶠ k in atTop, polymerNorm L 1 10 (v k) ≤ ENNReal.ofReal 2)
    (he : ∀ k X, IsPoly L 1 X → 2 < X.card → u k X ≤ v k X) :
    ∀ δ > (0:ℝ), ∀ᶠ k in atTop, polymerNorm L 1 0 (u k) ≤ ENNReal.ofReal δ := by
  intro δ hd
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).inv_tendsto_atTop
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop 2).and
    ((ht.mul_const 2).eventually_le_const (by rw [zero_mul]; exact half_pos hd))).exists
  filter_upwards [hv,h n _ (half_pos hd)] with k hk hu
  refine (envelope n (fun X hx hx' => he k X hx (hn.trans_lt hx'))).trans
    ((add_le_add hu (mul_le_mul_of_nonneg_left hk zero_le)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  change ((2:ℝ)^n)⁻¹ * 2 ≤ δ / 2 at hl
  exact ENNReal.ofReal_le_ofReal (by linarith)

end
end ConformalPhi4.Flow.FC.UV.Bulk
