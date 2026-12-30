import ConformalPhi4.BMSOrbitEstT
import ConformalPhi4.Lemma97Sm

/-! 由同一条轨道的 B2(ii)、B3 验证引理 9.7 使用的势与标度估计。
在 φ/10 上使用一次点值界，然后取十次方。 -/

open MeasureTheory Finset
open scoped Pointwise
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling Classical JetK
noncomputable section

theorem quarticOn_smul {σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}
    (Y : Set E3) (φ : Field σ hσ Z) (t : ℝ) :
    quarticOn Y (t • φ) = t^4 * quarticOn Y φ := by
  unfold quarticOn
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_right (s := Y))
    (ae_restrict_mem (μ := volume) (cb_meas x.val))] with y hy
  have he : fieldTrace (t • φ) x (zeroIndex 2) y = t * fieldTrace φ x (zeroIndex 2) y :=
    congrArg (fun f => f (⟨y,cb_sub_cube hy⟩ : ↥(cube x.val.pos))) (map_smul (traceL x (zeroIndex 2)) t φ)
  rw [he, mul_pow]

private theorem absorb_ten {p a g q r s J : ℝ} (hp0 : 0 ≤ p) (ha : 0 ≤ a) (hg : 0 < g) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : s ≤ 1/10 * r) (hj : J ≤ 2^8 * Real.exp (-(g/4) * q))
    (hp : 1/10 * p ≤ a * Real.exp (1/8 * g * ((1/10)^4 * q)) * Real.exp (s/2)) :
    J * (1+p)^10 ≤ 2^8 * (1+10*a)^10 * Real.exp (r/2) := by
  let t := 1/8 * g * ((1/10)^4 * q) + (1/10*r)/2
  have ht : 0 ≤ t := by unfold t; positivity
  have he : 1/10*p ≤ a * Real.exp t := by
    rw [mul_assoc, ← Real.exp_add] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold t; linarith)) ha)
  have hh : 1+p ≤ (1+10*a) * Real.exp t := by linarith only [he,Real.one_le_exp ht]
  have hex : -(g/4) * q + ↑(10:ℕ) * t ≤ r/2 := by
    unfold t
    push_cast
    nlinarith only [mul_nonneg hg.le hq]
  have hpow : (1+p)^10 ≤ ((1+10*a) * Real.exp t)^10 := by
    exact pow_le_pow_left₀ (by positivity) hh _
  refine (mul_le_mul hj hpow (by positivity) (by positivity)).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  calc _ = 2^8 * (1+10*a)^10 * Real.exp (-(g/4) * q + ↑(10:ℕ) * t) := by
          rw [Real.exp_add]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

def Plan.tenCost (P : Plan N) := 2^8 * (1 + 10 * (P.Gh / P.c))^10

namespace Orbit

variable (O : Orbit P e)

theorem exact_scale (x : Blk) (φ : Sm) :
    O.fldO.p x φ ≤ ((P.L:ℝ)^O.S.par.dφ)⁻¹ * O.fldO.p (up (L := P.L) x) φ := by
  have hl := zero_lt_one.trans P.L1
  change pn O.S.par P.L x φ ≤ _ * pn O.S.par P.L (up (L := P.L) x) φ
  rw [pn_apply,pn_apply,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Flow.FC.hpos O.S.par).le)
  apply C2_le _ (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hl.le _)) (apply_nonneg _ _))
  intro α ha y hy
  have hz := shrink_cube P.odd x (show (P.L:ℝ)⁻¹ • y ∈ (P.L:ℝ)⁻¹ • cube x.pos from ⟨y,hy,rfl⟩)
  have h := le_C2 (lv O.S.par P.L (x.lev+1) φ) ha hz
  rw [lv_succ _ _ P.odd.pos, pa_scl, scl_apply, smul_inv_smul₀ hl.ne', abs_mul] at h
  rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hl _)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    (h.trans (by rw [← lv_succ _ _ P.odd.pos]; exact le_rfl))
  exact (le_mul_of_one_le_right (Real.rpow_nonneg hl.le _) (one_le_pow₀ P.L1.le)).trans
    (le_abs_self _)

theorem estT_exact (he : P.A * e ≤ 1) (hv : P.coeff * e ≤ Real.log 2) :
    O.bulk.EstT ((P.L:ℝ)^O.S.par.dφ)⁻¹ P.T :=
  ⟨inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _),
    inv_le_one_of_one_le₀ (Real.one_le_rpow P.L1.le O.S.par.d0), P.T_ge, O.exact_scale,
    O.Q0,O.B1h,(O.estT he hv).B23,O.Vt0 hv⟩

theorem Vt_even (x : Blk) (φ : Sm) : O.Vt x (-φ) = O.Vt x φ := by
  unfold Vt fineT
  rw [O.loc_norm rfl,O.loc_norm rfl,map_neg]
  refine setIntegral_congr_fun (cb_meas x) fun y _ => ?_
  change wc _ _ _ (-((O.scale x.lev φ : E3 → ℝ) y)) = _
  unfold wc
  ring

/-- 在每个小粗聚合物删去至多八个细块后仍有十次幂界。 -/
theorem ten_insert (he : P.A * e ≤ 1) {i : ℕ} {Z W : Finset Blk}
    (hZ : IsPoly P.L (i+1) Z) (h8 : Z.card ≤ 8) (hw : W ⊆ kids P.L Z)
    (hw8 : W.card ≤ 8) {l : Blk} (hl : l ∈ Z) (φ f : Sm) (hf : ∀ l ∈ Z, O.fldO.p l f ≤ 1) :
    JetK.J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids P.L Z \ W, O.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 *
        (1 + O.fldO.p l φ)^10 ≤ P.tenCost * Real.exp (∑ z ∈ Z, O.fldO.Q z φ / 2) := by
  have hi := O.field_insert hZ h8 hw8 hl ((1/10:ℝ) • φ)
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/10),
    map_smul, map_smul, ← sum_div] at hi
  erw [quarticOn_smul] at hi
  have hQ : (∑ z ∈ Z, O.fldO.Q z ((1/10:ℝ) • φ)) ≤ 1/10 * ∑ z ∈ Z, O.fldO.Q z φ := by
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have h₁ := (O.fldO.Q_cvx z).2 (Set.mem_univ φ) (Set.mem_univ (0:Sm))
      (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
    rwa [smul_zero,add_zero,O.Q0,smul_zero,add_zero,smul_eq_mul] at h₁
  rw [← sum_div]
  exact absorb_ten (apply_nonneg _ _) (div_pos P.Ghp P.cp).le O.S.pos
    (sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
    (sum_nonneg fun z _ => O.fldO.Q_nonneg z φ) hQ (O.decay he hZ h8 hw φ f hf) hi

theorem est6 (he : P.A * e ≤ 1) : O.bulk.Est6 P.tenCost := by
  refine ⟨by unfold Plan.tenCost; positivity, O.Vt_even, ?_⟩
  intro l hl W hw hw8 φ f hf
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show l.lev ≠ 0 by omega)
  have hz : IsPoly P.L (i+1) {l} := ⟨Step.conn_singleton _ _, by simpa using hi⟩
  have h := O.ten_insert he hz (by simp) hw hw8 (mem_singleton_self l) φ f (by simpa using hf)
  rw [sum_singleton] at h
  exact h

end Orbit
end
end ConformalPhi4.BMS
