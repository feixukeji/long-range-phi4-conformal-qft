/-
引理 15.4 的第二半：幅度坏块。

`Q` 是层 `j` 的幅度坏块，`Q'` 是它的 `L^{j-1}`-子块且是终块时，场在 `Q'` 上处处 `≥ ½ a₀ h u_j^{-Δ}`，
所以它的 `φ⁴` 能量 `≥ (a₀h)⁴/(16 L⁶)`。
-/
import ConformalPhi4.CompetG

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

/-- 块上的 `φ⁴` 能量，以块的边长为单位（不含耦合）。 -/
noncomputable def en (Δ : ℝ) (L : ℕ) (Φ : Sm) (Q : Blk) : ℝ := ((L : ℝ) ^ Q.lev) ^ (4 * Δ - 3) * ∫ x in Qh L Q, (Φ : E3 → ℝ) x ^ 4

lemma Qh_vol {L : ℕ} (hL : 0 < L) (Q : Blk) : volume (Qh L Q) = ENNReal.ofReal (((L : ℝ) ^ Q.lev) ^ 3) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold Qh
  rw [volume_pi_pi]
  have : ∀ k : Fin 3, volume (Ico ((L : ℝ) ^ Q.lev * (Q.pos k - 1 / 2)) ((L : ℝ) ^ Q.lev * (Q.pos k + 1 / 2))) = ENNReal.ofReal ((L : ℝ) ^ Q.lev) := fun k => by
    rw [Real.volume_Ico]; congr 1; ring
  simp only [this]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

lemma Qh_Cq {L : ℕ} (Q : Blk) : Qh L Q ⊆ Cq L Q := fun _ hx k => Qh_dist hx k

lemma Cq_cpt (L : ℕ) (Q : Blk) : IsCompact (Cq L Q) := by
  have : Cq L Q = Set.pi univ fun k => Icc ((ctr L Q k : ℝ) - (L : ℝ) ^ Q.lev / 2) ((ctr L Q k : ℝ) + (L : ℝ) ^ Q.lev / 2) := by
    ext x; simp only [Cq, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, Set.mem_Icc]
    exact forall_congr' fun k => by rw [abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc

lemma int_Qh {L : ℕ} (Q : Blk) {f : E3 → ℝ} (hf : Continuous f) : IntegrableOn f (Qh L Q) :=
  (hf.continuousOn.integrableOn_compact (Cq_cpt L Q)).mono_set (Qh_Cq Q)

lemma en_nonneg {Δ : ℝ} {L : ℕ} (Φ : Sm) (Q : Blk) : 0 ≤ en Δ L Φ Q :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- 下界。 -/
lemma en_ge {Δ : ℝ} {L : ℕ} (hL : 0 < L) {Φ : Sm} {Q : Blk} {m : ℝ} (hm : 0 ≤ m) (h : ∀ x ∈ Cq L Q, m * ((L : ℝ) ^ Q.lev) ^ (-Δ) ≤ |(Φ : E3 → ℝ) x|) : m ^ 4 ≤ en Δ L Φ Q := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set u : ℝ := (L : ℝ) ^ Q.lev with hu
  have hu0 : 0 < u := by positivity
  have hv := Qh_vol hL Q
  have h1 : ∫ x in Qh L Q, (m * u ^ (-Δ)) ^ 4 ≤ ∫ x in Qh L Q, (Φ : E3 → ℝ) x ^ 4 := by
    refine setIntegral_mono_on (integrableOn_const (by rw [hv]; exact ENNReal.ofReal_ne_top)) (int_Qh Q ((sm_cont Φ).pow 4)) (Qh_meas Q) fun x hx => ?_
    have := pow_le_pow_left₀ (by positivity) (h x (Qh_Cq Q hx)) 4
    rwa [show |(Φ : E3 → ℝ) x| ^ 4 = (Φ : E3 → ℝ) x ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]] at this
  rw [setIntegral_const, smul_eq_mul, Measure.real, hv, ENNReal.toReal_ofReal (by positivity)] at h1
  unfold en
  rw [← hu]
  have h2 : u ^ (4 * Δ - 3) * (u ^ 3 * (m * u ^ (-Δ)) ^ 4) = m ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ (-Δ)) 4, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 3]
    have : u ^ (4 * Δ - 3) * u ^ ((3 : ℕ) : ℝ) * u ^ (-Δ * ((4 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
      convert Real.rpow_zero u using 2; push_cast; ring
    calc _ = m ^ 4 * (u ^ (4 * Δ - 3) * u ^ ((3 : ℕ) : ℝ) * u ^ (-Δ * ((4 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [this, mul_one]
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

namespace Cpt

variable {A : Alg} {T : A.Sta} {X : Cpt A T}

open Classical in
section

variable {N : ℕ} {w ϱ Ce : ℝ} {bQ : Blk → ℝ} (O : X.Ok N w ϱ Ce bQ)
variable {S : Strat A.C} (hS : S.nxt = A.nxt) {σ : A.C → Yc}

/-- 常数。 -/
noncomputable def CB (L N : ℕ) : ℝ := 3 * CΦ L N + 2 * (L : ℝ) ^ 6

lemma sub_Cq {Q Q' : Blk} (hl : Q'.lev + 1 = Q.lev) (hp : par A.L Q'.pos = Q.pos) : Cq A.L Q' ⊆ Cq A.L Q := fun x hx k => by
  have h1 := hx k
  have h2 := par_bound A.odd (Q'.pos k)
  have h3 : (2 : ℝ) * |((Q'.pos k : ℤ) : ℝ) - A.L * ((Q.pos k : ℤ) : ℝ)| ≤ A.L - 1 := by
    have : ((2 * |Q'.pos k - A.L * ((Q'.pos k + (A.L : ℤ) / 2) / A.L)| : ℤ) : ℝ) ≤ ((A.L - 1 : ℤ) : ℝ) := by exact_mod_cast h2
    rw [← hp]; push_cast at this; simpa [par] using this
  have hu : (0 : ℝ) < (A.L : ℝ) ^ Q'.lev := by have := Lpos (A := A); positivity
  have e : (ctr A.L Q' k : ℝ) - ctr A.L Q k = (A.L : ℝ) ^ Q'.lev * (((Q'.pos k : ℤ) : ℝ) - A.L * ((Q.pos k : ℤ) : ℝ)) := by
    simp only [ctr, ← hl]; push_cast; rw [pow_succ]; ring
  have h5 := abs_sub_le (x k) (ctr A.L Q' k) (ctr A.L Q k)
  rw [e, abs_mul, abs_of_pos hu] at h5
  rw [← hl, pow_succ]
  nlinarith

include hS O in
/-- **幅度坏块上场处处大。** -/
theorem Ok.amp_low (hN : 1 ≤ N) {Q Q' : Blk} (hQ : A.AB (Ef S σ) σ Q) (hl : Q'.lev + 1 = Q.lev) (hp : par A.L Q'.pos = Q.pos)
    (hreg : ∀ c ∈ Ef S σ, c.1.lev < Q.lev → ∀ x ∈ Cq A.L Q', x ∈ Sq A.L c.1 → Q.lev ≤ c.1.lev + 2 ∧ A.p c.1 (σ c) = 0) {x : E3} (hx : x ∈ Cq A.L Q') :
    |amp X Q σ| - CB A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) ≤ |(X.Phi S σ : E3 → ℝ) x| := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  have hΔ := O.Δ1
  have hu : (0 : ℝ) < (A.L : ℝ) ^ Q.lev := by positivity
  obtain ⟨hQs, hnsb, hinf, _⟩ := hQ
  have hk : 1 ≤ Q.lev := by omega
  have hsb : ¬ A.sb Q.lev Q.pos ∧ Q.lev ≤ A.J := ⟨hnsb, A.Cl_lev _ (T.Qs_cell _ hQs)⟩
  have hxQ : x ∈ Cq A.L Q := sub_Cq hl hp hx
  set y : E3 := ct A.L Q with hy
  have hyQ : y ∈ Cq A.L Q := ct_Cq Q
  set E := (Ef S σ).filter fun c => Q.lev ≤ c.1.lev with hE
  set F := (Ef S σ).filter fun c => ¬ Q.lev ≤ c.1.lev with hF
  set Ψ : Sm := X.B + ∑ c ∈ E, X.D.Ic A.L c.1 (σ c).1 with hΨ
  -- 导数
  have h1 : ∀ ν, ∀ z ∈ Cq A.L Q, |(pd ν Ψ : E3 → ℝ) z| ≤ CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) := by
    intro ν z hz
    have hb := O.B_big hk hsb (l := [ν]) (by simpa using hN) le_rfl hz
    have hs := O.sum_core E (fun c => (pw [ν] (X.D.Ic A.L c.1 (σ c).1) : E3 → ℝ) z) (x := z) (k := Q.lev) (fun c hc _ => by have := (Finset.mem_filter.1 hc).2; omega)
      (H := ϱ) (e := X.D.Δ + ([ν] : List (Fin 3)).length) (s := 5 / 3) (by linarith) (by norm_num) (by simp only [List.length_singleton]; push_cast; linarith)
      (fun c _ h => pw_supp (fun y hy => X.D.Ic_supp A.odd.pos c.1 _ fun h => hy (Bc_Sq _ h)) [ν] h) fun c hc h => by
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hc
        have h2 := (hinf c h4 (O.Sq_infl h hz)).2
        have hu : (0 : ℝ) < uu A.L c.1 := by positivity
        refine (X.D.om_bd A.odd.pos (N + 2) c.1 (σ c).1 [ν] (by simp) z (mem_univ _)).trans ?_
        have h3 := lam_pow hu le_rfl (le_refl ([ν] : List (Fin 3)).length) X.D.Δ
        rw [one_mul, one_pow, one_mul] at h3
        have h4 : X.D.om A.L (N + 2) c.1 (σ c).1 ≤ ϱ * (A.L : ℝ) ^ (5 / 3 * ((c.1.lev - Q.lev : ℕ) : ℝ)) := by
          refine (O.om1 c.1 c.2 (σ c)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have : (A.p c.1 (σ c) : ℝ) ≤ ((c.1.lev - Q.lev : ℕ) : ℝ) := by exact_mod_cast (by omega : A.p c.1 (σ c) ≤ c.1.lev - Q.lev)
          linarith
        have h5 := X.D.om_nonneg (L := A.L) (N + 2) c.1 (σ c).1
        calc _ = (uu A.L c.1 ^ (-X.D.Δ) * (uu A.L c.1)⁻¹ ^ ([ν] : List (Fin 3)).length) * X.D.om A.L (N + 2) c.1 (σ c).1 := by ring
          _ ≤ uu A.L c.1 ^ (-(X.D.Δ + ([ν] : List (Fin 3)).length)) * (ϱ * (A.L : ℝ) ^ (5 / 3 * ((c.1.lev - Q.lev : ℕ) : ℝ))) := mul_le_mul h3 h4 h5 (by positivity)
          _ = _ := by ring
    have e : (pd ν Ψ : E3 → ℝ) z = (pw [ν] X.B : E3 → ℝ) z + ∑ c ∈ E, (pw [ν] (X.D.Ic A.L c.1 (σ c).1) : E3 → ℝ) z := by
      rw [← pw_sum_apply, ← show pw [ν] Ψ = pd ν Ψ from rfl, hΨ, map_add]; rfl
    rw [e]
    simp only [List.length_singleton, Nat.cast_one] at hb hs
    refine (abs_add_le _ _).trans ((add_le_add hb hs).trans ?_)
    have := Le_le (A := A) (e := X.D.Δ + 1) (n := N + 2) (by have := X.D.hΔ'; have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                                                             push_cast; linarith)
    unfold CΦ CG
    have hV : 0 ≤ ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) := by positivity
    calc _ ≤ (A.L : ℝ) ^ (N + 2) * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) + 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ (N + 2) * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) := by gcongr
      _ = _ := by ring
  -- 中心处
  have h2 : (Ψ : E3 → ℝ) y = amp X Q σ := by
    show (X.B : E3 → ℝ) y + ((∑ c ∈ E, X.D.Ic A.L c.1 (σ c).1 : Sm) : E3 → ℝ) y = _
    rw [sm_sum_apply, amp, ← hy]
    congr 1
    refine (Finset.sum_subset_zero_on_sdiff (fun c hc => ?_) (fun c hc => ?_) fun _ _ => rfl).symm
    · obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨(hinf c h3 h4).1, h3⟩
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hc
      by_contra h5
      refine h4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h3).2, O.Sq_infl (x := y) ?_ hyQ⟩)
      by_contra h6
      exact h5 (X.D.Ic_supp A.odd.pos c.1 _ fun h => h6 (Bc_Sq _ h))
  have h3 := lip_conv (Cq_convex Q) h1 hyQ hxQ
  have h4 := Cq_diam hyQ hxQ
  have hC := CΦ_pos (A := A) (N := N)
  have h5 : 3 * (CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1))) * ‖x - y‖ ≤ 3 * CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
    have e : ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) * (A.L : ℝ) ^ Q.lev = ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
      rw [neg_add, Real.rpow_add hu, Real.rpow_neg_one]; field_simp
    calc _ ≤ 3 * (CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1))) * (A.L : ℝ) ^ Q.lev := by gcongr
      _ = 3 * CΦ A.L N * ϱ * (((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) * (A.L : ℝ) ^ Q.lev) := by ring
      _ = _ := by rw [e]
  -- 更细的层
  have h6 : |∑ c ∈ F, (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) x| ≤ 2 * (A.L : ℝ) ^ 6 * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
    set V := (A.L : ℝ) ^ 3 * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) with hV
    have hV0 : 0 ≤ V := by positivity
    refine (O.sum_lev F x _ (fun i => if i ∈ ({Q.lev - 1, Q.lev - 2} : Finset ℕ) then V else 0) (fun i => by positivity) (fun c _ h => ?_) fun c hc h => ?_).trans ?_
    · exact X.D.Ic_supp A.odd.pos c.1 _ fun h' => h (Bc_Sq _ h')
    · obtain ⟨h7, h8⟩ := Finset.mem_filter.1 hc
      obtain ⟨h9, h10⟩ := hreg c h7 (by omega) x hx h
      rw [if_pos (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
      have h11 := O.om1 c.1 c.2 (σ c)
      rw [h10, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h11
      have h12 := X.D.om_bd A.odd.pos (N + 2) c.1 (σ c).1 [] (by simp) x (mem_univ _)
      rw [List.length_nil, pow_zero, mul_one] at h12
      refine h12.trans ?_
      have h13 : uu A.L c.1 ^ (-X.D.Δ) ≤ (A.L : ℝ) ^ 3 * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
        have huc : (0 : ℝ) < uu A.L c.1 := by positivity
        have h14 : (A.L : ℝ) ^ Q.lev ≤ (A.L : ℝ) ^ 2 * uu A.L c.1 := by rw [← pow_add]; exact pow_up (by omega)
        have h15 := Real.rpow_le_rpow hu.le h14 (by linarith : 0 ≤ X.D.Δ)
        rw [Real.mul_rpow (by positivity) huc.le] at h15
        have h16 : ((A.L : ℝ) ^ 2) ^ X.D.Δ ≤ (A.L : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast (A.L : ℝ) 2, ← Real.rpow_mul hL.le, ← Real.rpow_natCast (A.L : ℝ) 3]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by have := X.D.hΔ'; push_cast; linarith)
        rw [Real.rpow_neg huc.le, Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc _ ≤ (uu A.L c.1 ^ X.D.Δ)⁻¹ * (((A.L : ℝ) ^ 2) ^ X.D.Δ * uu A.L c.1 ^ X.D.Δ) := by gcongr
          _ = ((A.L : ℝ) ^ 2) ^ X.D.Δ := by field_simp
          _ ≤ _ := h16
      calc _ ≤ ((A.L : ℝ) ^ 3 * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ)) * ϱ := mul_le_mul h13 h11 (X.D.om_nonneg _ _ _) (by positivity)
        _ = V := by rw [hV]; ring
    · have h7 : ∑ i ∈ Finset.range (A.J + 1), (if i ∈ ({Q.lev - 1, Q.lev - 2} : Finset ℕ) then V else 0) ≤ 2 * V := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hV0
        have h8 : ((Finset.range (A.J + 1)).filter fun i => i ∈ ({Q.lev - 1, Q.lev - 2} : Finset ℕ)).card ≤ 2 :=
          (Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2).trans Finset.card_le_two
        exact_mod_cast h8
      calc _ ≤ (A.L : ℝ) ^ 3 * (2 * V) := by gcongr
        _ = _ := by rw [hV]; ring
  have h7 : (X.Phi S σ : E3 → ℝ) x = (Ψ : E3 → ℝ) x + ∑ c ∈ F, (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) x := by
    show (X.B : E3 → ℝ) x + ((∑ c ∈ Ef S σ, X.D.Ic A.L c.1 (σ c).1 : Sm) : E3 → ℝ) x = (X.B : E3 → ℝ) x + ((∑ c ∈ E, X.D.Ic A.L c.1 (σ c).1 : Sm) : E3 → ℝ) x + _
    rw [sm_sum_apply, sm_sum_apply, add_assoc, hE, hF, Finset.sum_filter_add_sum_filter_not]
  rw [h7]
  have h8 := abs_sub_abs_le_abs_sub ((Ψ : E3 → ℝ) y) ((Ψ : E3 → ℝ) x)
  rw [abs_sub_comm] at h8
  have h9 := abs_sub_abs_le_abs_sub ((Ψ : E3 → ℝ) x) (-(∑ c ∈ F, (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) x))
  rw [sub_neg_eq_add, abs_neg] at h9
  rw [h2] at h8 h3
  have e : CB A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) = 3 * CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) + 2 * (A.L : ℝ) ^ 6 * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
    unfold CB; ring
  rw [e]
  linarith

end

end Cpt

end FC

end Flow

end ConformalPhi4
