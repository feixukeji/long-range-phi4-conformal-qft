/-
引理 14.2(b)：抽取系数 `α̃_P`、`F` 的系数、`V_{F₀}`、`g'`、`μ'` 的两组之差。
-/
import ConformalPhi4.PairJet

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster FSp

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}
  {E : FSp F} {T : Crd E} {p : Par} {K_S : ℝ}

namespace Dat

lemma ug (hp : p.Ok E K_S) : UC (fun q : Dat E T p => q.δ) (fun q => q.U.g) fun q => q.U.g :=
  UC.same δn fun q => (q.h.gμ hp).1

lemma uμ (hp : p.Ok E K_S) : UC (fun q : Dat E T p => q.δ) (fun q => q.U.μ) fun q => q.U.μ :=
  UC.same δn fun q => (q.h.gμ hp).2

lemma uct (hp : p.Ok E K_S) : UC (fun q : Dat E T p => q.δ) (fun q => E.ct (q.D true)) fun q => E.ct (q.D false) :=
  ⟨_, fun q => q.h.clct hp q.δn⟩

lemma uCp (hp : p.Ok E K_S) : UC (fun q : Dat E T p => q.δ) (fun q => (q.D true).Cp 0) fun q => (q.D false).Cp 0 :=
  ⟨_, fun q => q.h.clCp hp q.δn 0⟩

lemma ugL (hp : p.Ok E K_S) : UC (fun q : Dat E T p => q.δ) (fun q => E.gL q.U) fun q => E.gL q.U :=
  (UC.const δn _).mul (ug hp)

section

variable [MeasurableAdd₂ 𝔽] [MeasurableSMul₂ ℝ 𝔽]

lemma dxδ (i : DX E T p) : 0 ≤ i.1.1.δ := i.1.1.δn

/-- 小集上的各个量。 -/
theorem uDX (hL : 0 < L) (hB2 : E.B2) (hp : p.Ok E K_S) :
    (∀ m ≤ 4, UC (fun i : DX E T p => i.1.1.δ) (fun i => rj i.1.1.P (i.1.1.ζ true) i.1.1.U i.1.2 T.one m)
      fun i => rj i.1.1.P (i.1.1.ζ false) i.1.1.U i.1.2 T.one m) ∧
    (∀ ν, UC (fun i : DX E T p => i.1.1.δ) (fun i => rj i.1.1.P (i.1.1.ζ true) i.1.1.U i.1.2 (T.one + T.xc i.1.2 ν) 2)
      fun i => rj i.1.1.P (i.1.1.ζ false) i.1.1.U i.1.2 (T.one + T.xc i.1.2 ν) 2) ∧
    (∀ ν, UC (fun i : DX E T p => i.1.1.δ) (fun i => rj i.1.1.P (i.1.1.ζ true) i.1.1.U i.1.2 (T.xc i.1.2 ν) 2)
      fun i => rj i.1.1.P (i.1.1.ζ false) i.1.1.U i.1.2 (T.xc i.1.2 ν) 2) := by
  obtain ⟨J, hJ, h⟩ := jets (T := T) hL hB2 hp
  have h1 : ∀ i : DX E T p, ∀ x ∈ i.1.2, F.p x T.one ≤ 1 := fun i x hx =>
    (T.one_le x (i.2.1.2 x hx)).trans (by norm_num)
  have h2 : ∀ (i : DX E T p) ν, ∀ x ∈ i.1.2, F.p x (T.xc i.1.2 ν) ≤ 1 := fun i ν x hx =>
    (T.xc_le i.1.2 i.2.1 i.2.2 x hx ν).trans (by norm_num)
  refine ⟨fun m hm => ⟨J, fun i => h i.1.1 i.1.2 i.2.1 i.2.2 _ (h1 i) m hm⟩,
    fun ν => ⟨J, fun i => h i.1.1 i.1.2 i.2.1 i.2.2 _ (fun x hx => ?_) 2 (by norm_num)⟩,
    fun ν => ⟨J, fun i => h i.1.1 i.1.2 i.2.1 i.2.2 _ (h2 i ν) 2 (by norm_num)⟩⟩
  refine (map_add_le_add (F.p x) _ _).trans ?_
  have := T.one_le x (i.2.1.2 x hx)
  have := T.xc_le i.1.2 i.2.1 i.2.2 x hx ν
  linarith

/-- **`α̃_P` 的两组之差。** -/
theorem uAl (hL : 0 < L) (hB2 : E.B2) (hp : p.Ok E K_S) :
    UC (fun i : DX E T p => i.1.1.δ) (fun i => al0 T i.1.1.P (i.1.1.ζ true) i.1.1.U (i.1.1.D true) i.1.2)
      (fun i => al0 T i.1.1.P (i.1.1.ζ false) i.1.1.U (i.1.1.D false) i.1.2) ∧
    UC (fun i : DX E T p => i.1.1.δ) (fun i => al2 T i.1.1.P (i.1.1.ζ true) i.1.1.U (i.1.1.D true) i.1.2)
      (fun i => al2 T i.1.1.P (i.1.1.ζ false) i.1.1.U (i.1.1.D false) i.1.2) ∧
    UC (fun i : DX E T p => i.1.1.δ) (fun i => al4 T i.1.1.P (i.1.1.ζ true) i.1.1.U (i.1.1.D true) i.1.2)
      (fun i => al4 T i.1.1.P (i.1.1.ζ false) i.1.1.U (i.1.1.D false) i.1.2) ∧
    ∀ ν, UC (fun i : DX E T p => i.1.1.δ) (fun i => al1 T i.1.1.P (i.1.1.ζ true) i.1.1.U (i.1.1.D true) i.1.2 ν)
      (fun i => al1 T i.1.1.P (i.1.1.ζ false) i.1.1.U (i.1.1.D false) i.1.2 ν) := by
  obtain ⟨j1, j2, j3⟩ := uDX (T := T) hL hB2 hp
  have hδ : ∀ i : DX E T p, 0 ≤ i.1.1.δ := dxδ
  have c : ∀ c : ℝ, UC (fun i : DX E T p => i.1.1.δ) (fun _ => c) fun _ => c := UC.const hδ
  have g := (ug (T := T) hp).comp fun i : DX E T p => i.1.1
  have μ := (uμ (T := T) hp).comp fun i : DX E T p => i.1.1
  have t := (uct (T := T) hp).comp fun i : DX E T p => i.1.1
  have hc8 : ∀ i : DX E T p, (i.1.2.card : ℝ) ≤ 8 := fun i => by exact_mod_cast i.2.2
  have k : UC (fun i : DX E T p => i.1.1.δ) (fun i => (i.1.2.card : ℝ)) fun i => (i.1.2.card : ℝ) :=
    UC.same (M := 8) hδ fun i => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hc8 i
  have k' : UC (fun i : DX E T p => i.1.1.δ) (fun i => (i.1.2.card : ℝ)⁻¹) fun i => (i.1.2.card : ℝ)⁻¹ :=
    UC.same (M := 1) hδ fun i => by
      rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast card_pos.2 i.2.1.1.1)
  have v0 := (k.mul ((((c 3).mul g).mul (t.pow hδ 2)).sub (μ.mul t))).exp hδ
  have v2 := ((c 2).mul k).mul (μ.sub (((c 6).mul g).mul t))
  have v4 := ((c 24).mul k).mul g
  have e := v0.mul k'
  refine ⟨e.mul (j1 0 (by norm_num)), (e.mul (c (1 / 2))).mul ((j1 2 (by norm_num)).add ((j1 0 (by norm_num)).mul v2)),
    (e.mul (c (1 / 24))).mul ((((j1 4 le_rfl).add (((c 6).mul (j1 2 (by norm_num))).mul v2)).add
      ((j1 0 (by norm_num)).mul v4)).add (((c 3).mul (j1 0 (by norm_num))).mul (v2.pow hδ 2))),
    fun ν => (e.mul (c (1 / 2))).mul (((j2 ν).sub (j1 2 (by norm_num))).sub (j3 ν))⟩

lemma clos_small {W X : Finset Blk} (h : X ∈ clos L W) : IsPoly L 0 X ∧ X.card ≤ 8 :=
  ⟨(mem_filter.1 h).2.1, (mem_filter.1 h).2.2.1⟩

/-- **`F_R` 的系数的两组之差。** -/
theorem uaR (hL : 0 < L) (hB2 : E.B2) (hp : p.Ok E K_S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : Dat E T p) (W : Finset Blk) (x : Blk) (i : Fin 6),
      Cl q.δ M (aR T q.P (q.ζ true) q.U (q.D true) W x i) (aR T q.P (q.ζ false) q.U (q.D false) W x i) := by
  obtain ⟨a0, a2, a4, a1⟩ := uAl (T := T) hL hB2 hp
  have hδ : ∀ i : DX E T p, 0 ≤ i.1.1.δ := dxδ
  have key : ∀ i : Fin 6, ∃ M : ℝ, 0 ≤ M ∧ ∀ j : DX E T p, Cl j.1.1.δ M
      ((![al4 T j.1.1.P (j.1.1.ζ true) j.1.1.U (j.1.1.D true) j.1.2, al2 T j.1.1.P (j.1.1.ζ true) j.1.1.U (j.1.1.D true) j.1.2,
        al1 T j.1.1.P (j.1.1.ζ true) j.1.1.U (j.1.1.D true) j.1.2 0, al1 T j.1.1.P (j.1.1.ζ true) j.1.1.U (j.1.1.D true) j.1.2 1,
        al1 T j.1.1.P (j.1.1.ζ true) j.1.1.U (j.1.1.D true) j.1.2 2,
        al0 T j.1.1.P (j.1.1.ζ true) j.1.1.U (j.1.1.D true) j.1.2] : Fin 6 → ℝ) i)
      ((![al4 T j.1.1.P (j.1.1.ζ false) j.1.1.U (j.1.1.D false) j.1.2, al2 T j.1.1.P (j.1.1.ζ false) j.1.1.U (j.1.1.D false) j.1.2,
        al1 T j.1.1.P (j.1.1.ζ false) j.1.1.U (j.1.1.D false) j.1.2 0, al1 T j.1.1.P (j.1.1.ζ false) j.1.1.U (j.1.1.D false) j.1.2 1,
        al1 T j.1.1.P (j.1.1.ζ false) j.1.1.U (j.1.1.D false) j.1.2 2,
        al0 T j.1.1.P (j.1.1.ζ false) j.1.1.U (j.1.1.D false) j.1.2] : Fin 6 → ℝ) i) := by
    intro i
    fin_cases i
    · exact a4.nn hδ
    · exact a2.nn hδ
    · exact (a1 0).nn hδ
    · exact (a1 1).nn hδ
    · exact (a1 2).nn hδ
    · exact a0.nn hδ
  choose M hM0 hM using key
  refine ⟨(2 ^ (2 * 14 + 1) ^ 3 : ℕ) * ∑ i, M i, mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hM0 i), ?_⟩
  intro q W x i
  have hc : ((clos L W).filter fun X => x ∈ X).card ≤ 2 ^ (2 * 14 + 1) ^ 3 := by
    refine card_small_le hL (i := 0) (x := x) fun X hX => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hX
    obtain ⟨h3, h4⟩ := clos_small h1
    exact ⟨h3.1, h4, h3.2, h2⟩
  have hMi : M i ≤ ∑ i, M i := single_le_sum (fun i _ => hM0 i) (mem_univ i)
  refine (Cl.sum (δ := q.δ) (M := M i) _ fun X hX => ?_).mono q.δn
    (mul_le_mul (Nat.cast_le.2 hc) hMi (hM0 i) (Nat.cast_nonneg _))
  obtain ⟨h3, h4⟩ := clos_small (mem_filter.1 hX).1
  exact hM i ⟨(q, X), h3, h4⟩

/-- `v^{(p)}` 的两组之差。 -/
theorem uvp (hp : p.Ok E K_S) (k : ℕ) :
    UC (fun i : Dat E T p × E3 => i.1.δ) (fun i => E.vp (i.1.D true) k i.2) fun i => E.vp (i.1.D false) k i.2 := by
  have hδ : ∀ i : Dat E T p × E3, 0 ≤ i.1.δ := fun i => i.1.δn
  have h1 : UC (fun i : Dat E T p × E3 => i.1.δ) (fun i => (i.1.D true).C ((L : ℝ) • i.2)) fun i =>
      (i.1.D false).C ((L : ℝ) • i.2) := ⟨_, fun i => i.1.h.clC hp i.1.δn i.1.δ1 _⟩
  have h2 : UC (fun i : Dat E T p × E3 => i.1.δ) (fun i => (i.1.D true).Cp i.2) fun i => (i.1.D false).Cp i.2 :=
    ⟨_, fun i => i.1.h.clCp hp i.1.δn _⟩
  exact (((UC.const hδ _).mul h1).pow hδ k).sub (h2.pow hδ k)

lemma vp_meas (q : Dat E T p) (b : Bool) (k : ℕ) : Measurable (E.vp (q.D b) k) := by
  have h1 : Measurable fun x : E3 => (L : ℝ) • x := measurable_const_smul (L : ℝ)
  exact ((((q.h.ok b).Cm.comp h1).const_mul _).pow_const k).sub ((q.h.Cpm b).pow_const k)

/-- 截面。 -/
def sec (W : Finset Blk) (x : E3) : Set E3 := {y | (x, y) ∈ tX W}

lemma sec_meas (W : Finset Blk) (x : E3) : MeasurableSet (sec W x) := measurable_prodMk_left (tX_meas W)

lemma sec_vol (W : Finset Blk) (x : E3) : (volume : Measure E3) (sec W x) ≤ 2 := by
  by_cases h : 3 ≤ W.card
  · have : sec W x = ∅ := by unfold sec; rw [tX_empty h]; rfl
    rw [this]; simp
  · have h1 : sec W x ⊆ cbU W := fun y hy => by
      obtain ⟨a, _, b, hb, _, h2, _⟩ := hy
      exact Set.mem_biUnion hb h2
    refine (measure_mono h1).trans ((cbU_vol W).trans ?_)
    exact_mod_cast (by omega : W.card ≤ 2)

/-- 截面上的积分的两组之差。 -/
theorem ucs (hp : p.Ok E K_S) (k : ℕ) : UC (fun i : Dat E T p × (Finset Blk × E3) => i.1.δ)
    (fun i => E.csec (i.1.D true) k i.2.1 i.2.2) fun i => E.csec (i.1.D false) k i.2.1 i.2.2 := by
  obtain ⟨M, hM⟩ := uvp (T := T) hp k
  have hf : ∀ i : Dat E T p × (Finset Blk × E3), IsFiniteMeasure ((volume : Measure E3).restrict (sec i.2.1 i.2.2)) :=
    fun i => ⟨by rw [Measure.restrict_apply_univ]; exact (sec_vol _ _).trans_lt (by simp)⟩
  have hm : ∀ (i : Dat E T p × (Finset Blk × E3)) b, AEStronglyMeasurable (fun y => E.vp (i.1.D b) k (i.2.2 - y))
      ((volume : Measure E3).restrict (sec i.2.1 i.2.2)) := fun i b =>
    ((vp_meas i.1 b k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine UC.integral (I := Dat E T p × (Finset Blk × E3)) (V := 2) (fun i => i.1.δn)
    (m := fun i => (volume : Measure E3).restrict (sec i.2.1 i.2.2)) (fun i => ?_)
    (a := fun i y => E.vp (i.1.D true) k (i.2.2 - y)) (a' := fun i y => E.vp (i.1.D false) k (i.2.2 - y))
    (fun i => hm i true) (fun i => hm i false)
    ⟨M, fun i => Eventually.of_forall fun y => hM (i.1, i.2.2 - y)⟩
  rw [Measure.real, Measure.restrict_apply_univ]
  exact ENNReal.toReal_mono (by simp) (sec_vol _ _)

lemma csec_meas (q : Dat E T p) (b : Bool) (k : ℕ) (W : Finset Blk) : Measurable (E.csec (q.D b) k W) := by
  have h1 : E.csec (q.D b) k W = fun x => ∫ y, (tX W).indicator (fun r : E3 × E3 => E.vp (q.D b) k (r.1 - r.2)) (x, y) := by
    funext x
    show ∫ y in sec W x, E.vp (q.D b) k (x - y) = _
    rw [← integral_indicator (sec_meas W x)]
    rfl
  rw [h1]
  have h2 : Measurable ((tX W).indicator fun r : E3 × E3 => E.vp (q.D b) k (r.1 - r.2)) :=
    ((vp_meas q b k).comp (measurable_fst.sub measurable_snd)).indicator (tX_meas W)
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E3))).measurable

/-- **`F_Q` 的系数的两组之差。** -/
theorem uaQ (hp : p.Ok E K_S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : Dat E T p) (W : Finset Blk) (x : E3) (i : Fin 6),
    Cl q.δ M (E.aQ q.U (q.D true) W x i) (E.aQ q.U (q.D false) W x i) := by
  have hδ : ∀ i : Dat E T p × (Finset Blk × E3), 0 ≤ i.1.δ := fun i => i.1.δn
  have c : ∀ c : ℝ, UC (fun i : Dat E T p × (Finset Blk × E3) => i.1.δ) (fun _ => c) fun _ => c := UC.const hδ
  have g := (ugL (T := T) hp).comp fun i : Dat E T p × (Finset Blk × E3) => i.1
  have t := (uCp (T := T) hp).comp fun i : Dat E T p × (Finset Blk × E3) => i.1
  have u := ((c 36).mul (g.pow hδ 2)).mul (ucs hp 2)
  have v := ((c 48).mul (g.pow hδ 2)).mul (ucs hp 3)
  have w := ((c 12).mul (g.pow hδ 2)).mul (ucs hp 4)
  have key : ∀ i : Fin 6, ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Dat E T p × (Finset Blk × E3), Cl j.1.δ M
      (E.aQ j.1.U (j.1.D true) j.2.1 j.2.2 i) (E.aQ j.1.U (j.1.D false) j.2.1 j.2.2 i) := by
    intro i
    fin_cases i
    · exact u.nn hδ
    · exact (v.sub (((c 6).mul t).mul u)).nn hδ
    · exact (c 0).nn hδ
    · exact (c 0).nn hδ
    · exact (c 0).nn hδ
    · exact (((((c 3).mul (t.pow hδ 2)).mul u).sub (t.mul v)).add w).nn hδ
  choose M hM0 hM using key
  refine ⟨∑ i, M i, sum_nonneg fun i _ => hM0 i, fun q W x i => (hM i (q, (W, x))).mono q.δn ?_⟩
  exact single_le_sum (fun i _ => hM0 i) (mem_univ i)

lemma aQ_meas (q : Dat E T p) (b : Bool) (W : Finset Blk) (i : Fin 6) : Measurable fun x => E.aQ q.U (q.D b) W x i := by
  have h2 := csec_meas q b 2 W
  have h3 := csec_meas q b 3 W
  fin_cases i
  · exact h2.const_mul _
  · exact (h3.const_mul _).sub ((h2.const_mul _).const_mul _)
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact (((h2.const_mul _).const_mul _).sub ((h3.const_mul _).const_mul _)).add ((csec_meas q b 4 W).const_mul _)

end

end Dat

end

end Flow

end ConformalPhi4
