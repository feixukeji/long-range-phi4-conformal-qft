/-
引理 14.2(b)：`V_{F₀}`、`g'`、`μ'`、`w'` 的两组之差。
-/
import ConformalPhi4.PairCoef

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster FSp

attribute [local irreducible] Dg

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}
  {E : FSp F} {T : Crd E} {p : Par} {K_S : ℝ}

lemma card_kids_le (A : Finset Blk) : (kids L A).card ≤ A.card * (2 * L + 1) ^ 3 := by
  refine card_biUnion_le_card_mul _ _ _ fun l _ => ?_
  exact card_image_le.trans ((card_filter_le _ _).trans (card_box _ _).le)

lemma card_clos_le {W : Finset Blk} (hW : W.card ≤ 8) : (clos L W).card ≤ 2 ^ (8 * (2 * L + 1) ^ 3) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) ((card_kids_le W).trans (Nat.mul_le_mul_right _ hW))

lemma sm_small {l W : _} (hW : W ∈ sm L l) : W ⊆ nb {l} ∧ Conn (Tch L) W ∧ W.card ≤ 8 := mem_SmA.1 (mem_filter.1 hW).1

lemma sm_lev {l : Blk} {W : Finset Blk} (hW : W ∈ sm L l) : ∀ x ∈ W, x.lev = l.lev := fun x hx =>
  nb_lev (i := l.lev) (Z := {l}) (fun y hy => by rw [mem_singleton.1 hy]) x ((sm_small hW).1 hx)

lemma card_sm (hL : 0 < L) (l : Blk) : (sm L l).card ≤ Dg L := by
  have h := card_SmA_le hL (i := l.lev) (A := nb {l})
    (nb_lev (i := l.lev) (Z := {l}) fun y hy => by rw [mem_singleton.1 hy]) l
  exact_mod_cast h

namespace Dat

variable [MeasurableAdd₂ 𝔽] [MeasurableSMul₂ ℝ 𝔽]

/-- **`V_{F₀}(l)` 的两组之差。** -/
theorem uE0 (hL : 0 < L) (hB2 : E.B2) (hp : p.Ok E K_S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : Dat E T p) (l : Blk),
    Cl q.δ M (E0 T q.P (q.ζ true) q.U (q.D true) l) (E0 T q.P (q.ζ false) q.U (q.D false) l) := by
  obtain ⟨a0, a2, a4, _⟩ := uAl (T := T) hL hB2 hp
  have hδ : ∀ i : DX E T p, 0 ≤ i.1.1.δ := dxδ
  have t := (uct (T := T) hp).comp fun i : DX E T p => i.1.1
  have c3 : UC (fun i : DX E T p => i.1.1.δ) (fun _ => (3 : ℝ)) fun _ => 3 := UC.const hδ 3
  obtain ⟨M, hM0, hM⟩ := ((a0.add (t.mul a2)).add ((c3.mul (t.pow hδ 2)).mul a4)).nn hδ
  -- `F_Q` 的常数项
  obtain ⟨Mc, hMc⟩ := ucs (T := T) hp 4
  have hδ' : ∀ i : Dat E T p × (Finset Blk × Blk), 0 ≤ i.1.δ := fun i => i.1.δn
  have u1 : UC (fun i : Dat E T p × (Finset Blk × Blk) => i.1.δ) (fun i => ∫ x in cb i.2.2, E.csec (i.1.D true) 4 i.2.1 x)
      fun i => ∫ x in cb i.2.2, E.csec (i.1.D false) 4 i.2.1 x := by
    refine UC.integral (I := Dat E T p × (Finset Blk × Blk)) (V := 1) hδ'
      (m := fun i => (volume : Measure E3).restrict (cb i.2.2)) (fun i => ?_)
      (a := fun i => E.csec (i.1.D true) 4 i.2.1) (a' := fun i => E.csec (i.1.D false) 4 i.2.1)
      (fun i => (csec_meas i.1 true 4 _).aestronglyMeasurable) (fun i => (csec_meas i.1 false 4 _).aestronglyMeasurable)
      ⟨Mc, fun i => Eventually.of_forall fun y => hMc (i.1, (i.2.1, y))⟩
    simp
  have g := (ugL (T := T) hp).comp fun i : Dat E T p × (Finset Blk × Blk) => i.1
  obtain ⟨M', hM'0, hM'⟩ := (((UC.const hδ' 12).mul (g.pow hδ' 2)).mul u1).nn hδ'
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ W : Finset Blk, W.card ≤ 8 → ((clos L W).card : ℝ) ≤ N :=
    ⟨((2 ^ (8 * (2 * L + 1) ^ 3) : ℕ) : ℝ), Nat.cast_nonneg _, fun W hW => Nat.cast_le.2 (card_clos_le hW)⟩
  obtain ⟨N', hN'0, hN'⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ l : Blk, ((sm L l).card : ℝ) ≤ N :=
    ⟨Dg L, Nat.cast_nonneg _, fun l => Nat.cast_le.2 (card_sm hL l)⟩
  have hF : ∀ (q : Dat E T p) (W : Finset Blk) (l : Blk), W.card ≤ 8 →
      Cl q.δ (M' + N * (8 * M)) (F0 T q.P (q.ζ true) q.U (q.D true) W l) (F0 T q.P (q.ζ false) q.U (q.D false) W l) := by
    intro q W l hW
    refine (hM' (q, (W, l))).add ((Cl.sum (δ := q.δ) (M := 8 * M) (clos L W) fun X hX => ?_).mono q.δn
      (mul_le_mul_of_nonneg_right (hN W hW) (by positivity)))
    obtain ⟨h1, h2⟩ := clos_small hX
    refine (Cl.sum (δ := q.δ) (M := M) _ fun x _ => hM ⟨(q, X), h1, h2⟩).mono q.δn (mul_le_mul_of_nonneg_right ?_ hM0)
    exact_mod_cast (card_filter_le _ _).trans h2
  refine ⟨N' * (M' + N * (8 * M)), by positivity, fun q l => ?_⟩
  unfold E0
  split_ifs with hl
  · exact (Cl.sum (δ := q.δ) (sm L l) fun W hW => hF q W l (sm_small hW).2.2).mono q.δn
      (mul_le_mul_of_nonneg_right (hN' l) (by positivity))
  · exact Cl.same q.δn (by rw [abs_zero]; positivity)

lemma vp_zero (q : Dat E T p) (b : Bool) (k : ℕ) {x : E3} (hx : 1 ≤ ‖x‖) : E.vp (q.D b) k x = 0 := by
  rw [vp, q.h.supp b x hx, sub_self]

/-- `∫ v^{(p)}` 的两组之差。 -/
theorem uvI (hp : p.Ok E K_S) (k : ℕ) : UC (fun q : Dat E T p => q.δ) (fun q => ∫ x, E.vp (q.D true) k x)
    fun q => ∫ x, E.vp (q.D false) k x := by
  obtain ⟨M, hM⟩ := uvp (T := T) hp k
  have h1 : ∀ (q : Dat E T p) b, ∫ x, E.vp (q.D b) k x = ∫ x in Metric.ball (0 : E3) 1, E.vp (q.D b) k x := fun q b =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => vp_zero q b k (by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx; exact hx)).symm
  simp only [h1]
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact UC.integral (I := Dat E T p) (m := fun _ => (volume : Measure E3).restrict (Metric.ball 0 1)) δn (fun _ => le_rfl)
    (a := fun q => E.vp (q.D true) k) (a' := fun q => E.vp (q.D false) k)
    (fun q => (vp_meas q true k).aestronglyMeasurable) (fun q => (vp_meas q false k).aestronglyMeasurable)
    ⟨M, fun q => Eventually.of_forall fun y => hM (q, y)⟩

/-- **`g'` 与 `μ'` 的两组之差。** -/
theorem ugμ (hL : 0 < L) (hB2 : E.B2) (hp : p.Ok E K_S) :
    UC (fun q : Dat E T p => q.δ) (fun q => gn T q.P (q.ζ true) q.U (q.D true))
      (fun q => gn T q.P (q.ζ false) q.U (q.D false)) ∧
    UC (fun q : Dat E T p => q.δ) (fun q => μn T q.P (q.ζ true) q.U (q.D true))
      fun q => μn T q.P (q.ζ false) q.U (q.D false) := by
  obtain ⟨_, a2, a4, _⟩ := uAl (T := T) hL hB2 hp
  obtain ⟨M2, h2⟩ := a2
  obtain ⟨M4, h4⟩ := a4
  have hs : ∀ X ∈ sm L Δ₀, IsPoly L 0 X ∧ X.card ≤ 8 := fun X hX =>
    ⟨⟨(sm_small hX).2.1, sm_lev hX⟩, (sm_small hX).2.2⟩
  have c : ∀ c : ℝ, UC (fun q : Dat E T p => q.δ) (fun _ => c) fun _ => c := UC.const δn
  have A4 : UC (fun q : Dat E T p => q.δ) (fun q => A4 T q.P (q.ζ true) q.U (q.D true))
      fun q => FSp.A4 T q.P (q.ζ false) q.U (q.D false) :=
    (c _).mul (UC.sum δn (s := fun _ => sm L Δ₀) (fun _ => card_sm hL Δ₀)
      ⟨M4, fun q X hX => h4 ⟨(q, X), hs X hX⟩⟩)
  have A2 : UC (fun q : Dat E T p => q.δ) (fun q => A2 T q.P (q.ζ true) q.U (q.D true))
      fun q => FSp.A2 T q.P (q.ζ false) q.U (q.D false) :=
    (c _).mul (UC.sum δn (s := fun _ => sm L Δ₀) (fun _ => card_sm hL Δ₀)
      ⟨M2, fun q X hX => h2 ⟨(q, X), hs X hX⟩⟩)
  have g := ugL (T := T) hp
  have μ := uμ (T := T) hp
  have t := uCp (T := T) hp
  exact ⟨(g.sub (((c 36).mul (uvI hp 2)).mul (g.pow δn 2))).sub A4,
    ((((c _).mul μ).sub (((c 48).mul (uvI hp 3)).mul (g.pow δn 2))).sub A2).sub (((c 6).mul t).mul A4)⟩

/-- `w_L` 的界。 -/
lemma wL_le (hL : 0 < L) {w : E3 → ℝ} {B s : ℝ} (hB : 0 ≤ B) (hw : ∀ x ≠ 0, |w x| ≤ B * ‖x‖ ^ (-s)) (d : ℝ) {x : E3} (hx : x ≠ 0) :
    |(L : ℝ) ^ d * w ((L : ℝ) • x)| ≤ (L : ℝ) ^ (d - s) * B * ‖x‖ ^ (-s) := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := hw ((L : ℝ) • x) (smul_ne_zero hLp.ne' hx)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLp, Real.mul_rpow hLp.le (norm_nonneg x)] at h1
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [sub_eq_add_neg, Real.rpow_add hLp]; ring

lemma one_le_rp {x : E3} (hx : x ≠ 0) (h1 : ‖x‖ < 1) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ ‖x‖ ^ (-s) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.2 hx) h1.le (by linarith)

/-- **`w' = v + w_L`：在 `𝒲` 中有界，两组之差 `O(δ)`。** -/
theorem ucw (hL : 0 < L) (hp : p.Ok E K_S) : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ q : Dat E T p,
    (∀ b, (E.cwn q.U (q.D b)).Ok B') ∧ (E.cwn q.U (q.D true)).Nr (E.cwn q.U (q.D false)) (B' * q.δ) := by
  have hB := hp.B0
  have hδ : ∀ i : Dat E T p × E3, 0 ≤ i.1.δ := fun i => i.1.δn
  obtain ⟨M1, hM10, h1⟩ := (uvp (T := T) hp 1).nn hδ
  obtain ⟨M2, hM20, h2⟩ := (uvp (T := T) hp 2).nn hδ
  obtain ⟨M3, hM30, h3⟩ := (uvp (T := T) hp 3).nn hδ
  set l1 := (L : ℝ) ^ (2 * E.dφ - 7 / 4) * p.B with hl1
  set l2 := (L : ℝ) ^ (4 * E.dφ - 13 / 4) * p.B with hl2
  set l3 := (L : ℝ) ^ (6 * E.dφ - 19 / 4) * p.B with hl3
  have p1 : 0 ≤ l1 := by positivity
  have p2 : 0 ≤ l2 := by positivity
  have p3 : 0 ≤ l3 := by positivity
  set B' := 1 + p.B + M1 + M2 + M3 + l1 + l2 + l3 with hB'
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hsm : ∀ {M s : ℝ} {k : ℕ} {l : ℝ} {w : E3 → ℝ} {d : ℝ} (q : Dat E T p) (b : Bool), 0 ≤ M → 0 ≤ s → M + l ≤ B' →
      (∀ x, |E.vp (q.D b) k x| ≤ M) → (∀ x ≠ 0, |(L : ℝ) ^ d * w ((L : ℝ) • x)| ≤ l * ‖x‖ ^ (-s)) →
      ∀ x ≠ 0, |E.vp (q.D b) k x + (L : ℝ) ^ d * w ((L : ℝ) • x)| ≤ B' * ‖x‖ ^ (-s) := by
    intro M s k l w d q b hM hs hMl hv hw x hx
    refine (abs_add_le _ _).trans ?_
    have hr : 0 ≤ ‖x‖ ^ (-s) := by positivity
    have e1 : |E.vp (q.D b) k x| ≤ M * ‖x‖ ^ (-s) := by
      by_cases h : 1 ≤ ‖x‖
      · rw [vp_zero q b k h, abs_zero]; positivity
      · exact (hv x).trans (le_mul_of_one_le_right hM (one_le_rp hx (not_le.1 h) hs))
    have := mul_le_mul_of_nonneg_right hMl hr
    have e2 := hw x hx
    linarith
  have hdf : ∀ {M s : ℝ} {k : ℕ} {t : ℝ} (q : Dat E T p) (x : E3), x ≠ 0 → 0 ≤ s → 0 ≤ M → M ≤ B' →
      Cl q.δ M (E.vp (q.D true) k x) (E.vp (q.D false) k x) →
      |E.vp (q.D true) k x + t - (E.vp (q.D false) k x + t)| ≤ B' * q.δ * ‖x‖ ^ (-s) := by
    intro M s k t q x hx hs hM0 hM hc
    rw [add_sub_add_right_eq_sub]
    have hr : 0 ≤ ‖x‖ ^ (-s) := by positivity
    have hq := q.δn
    by_cases h : 1 ≤ ‖x‖
    · rw [vp_zero q _ k h, vp_zero q _ k h, sub_self, abs_zero]
      have : 0 ≤ B' := hM0.trans hM
      positivity
    · refine hc.d.trans ((mul_le_mul_of_nonneg_right hM hq).trans ?_)
      exact le_mul_of_one_le_right (mul_nonneg (hM0.trans hM) hq) (one_le_rp hx (not_le.1 h) hs)
  refine ⟨B', by positivity, fun q => ⟨fun b => ?_, ?_⟩⟩
  · have hv1 : ∀ x, |E.vp (q.D b) 1 x| ≤ M1 := fun x => by cases b; exacts [(h1 (q, x)).r, (h1 (q, x)).l]
    have hv2 : ∀ x, |E.vp (q.D b) 2 x| ≤ M2 := fun x => by cases b; exacts [(h2 (q, x)).r, (h2 (q, x)).l]
    have hv3 : ∀ x, |E.vp (q.D b) 3 x| ≤ M3 := fun x => by cases b; exacts [(h3 (q, x)).r, (h3 (q, x)).l]
    have ho := q.h.ok b
    have hm : Measurable fun x : E3 => (L : ℝ) • x := measurable_const_smul (L : ℝ)
    have hbig : ∀ {x : E3}, 1 ≤ ‖x‖ → 1 ≤ ‖(L : ℝ) • x‖ := fun hx => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLp]
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    exact {
      Cm := q.h.Cpm b
      m1 := (vp_meas q b 1).add ((ho.m1.comp hm).const_mul _)
      m2 := (vp_meas q b 2).add ((ho.m2.comp hm).const_mul _)
      m3 := (vp_meas q b 3).add ((ho.m3.comp hm).const_mul _)
      C_le := fun x => (q.h.Cp_le b x).trans (by linarith)
      C_sub := fun x => (q.h.Cp_sub b x).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      s1 := fun x hx => by
        show E.vp (q.D b) 1 x + _ * q.U.w1 _ = 0
        have e := ho.s1 _ (hbig hx)
        change q.U.w1 _ = 0 at e
        rw [vp_zero q b 1 hx, e, mul_zero, add_zero]
      s2 := fun x hx => by
        show E.vp (q.D b) 2 x + _ * q.U.w2 _ = 0
        have e := ho.s2 _ (hbig hx)
        change q.U.w2 _ = 0 at e
        rw [vp_zero q b 2 hx, e, mul_zero, add_zero]
      s3 := fun x hx => by
        show E.vp (q.D b) 3 x + _ * q.U.w3 _ = 0
        have e := ho.s3 _ (hbig hx)
        change q.U.w3 _ = 0 at e
        rw [vp_zero q b 3 hx, e, mul_zero, add_zero]
      l1 := hsm q b hM10 (by norm_num) (by linarith) hv1 fun x hx => wL_le hL hB ho.l1 _ hx
      l2 := hsm q b hM20 (by norm_num) (by linarith) hv2 fun x hx => wL_le hL hB ho.l2 _ hx
      l3 := hsm q b hM30 (by norm_num) (by linarith) hv3 fun x hx => wL_le hL hB ho.l3 _ hx }
  · have hB1 : 1 ≤ B' := by linarith
    have hq := q.δn
    have hBB : p.B * q.δ ≤ B' * q.δ := mul_le_mul_of_nonneg_right (by linarith) hq
    exact ⟨fun x => (q.h.nCp x).trans hBB,
      fun x => (q.h.nCps x).trans (mul_le_mul_of_nonneg_right hBB (by positivity)),
      fun x hx => hdf q x hx (by norm_num) hM10 (by linarith) (h1 (q, x)),
      fun x hx => hdf q x hx (by norm_num) hM20 (by linarith) (h2 (q, x)),
      fun x hx => hdf q x hx (by norm_num) hM30 (by linarith) (h3 (q, x))⟩

end Dat

end

end Flow

end ConformalPhi4
