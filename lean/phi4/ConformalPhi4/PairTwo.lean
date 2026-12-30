/-
引理 14.2(b)：由 `StepHyp` 得到成对的一步估计的前提 `TwoHyp`，`τ = 1/(C δ)`。
-/
import ConformalPhi4.PairNew
import ConformalPhi4.PairNext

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

lemma up_of_kids (hodd : Odd L) {l : Blk} (hl : l.lev = 1) {x : Blk} (hx : x ∈ kids L {l}) : up (L := L) x = l := by
  have h1 := (mem_kids hodd (i := 0) (A := {l}) fun y hy => by rw [mem_singleton.1 hy, hl]).1 hx
  rwa [mem_singleton] at h1

namespace Dat

variable [MeasurableAdd₂ 𝔽] [MeasurableSMul₂ ℝ 𝔽]

lemma Fx_eq (q : Dat E T p) (b : Bool) (W : Finset Blk) {l : Blk} (hl : l.lev = 1) :
    Fx T q.P (q.ζ b) q.U (q.D b) W l = E.Fl l (E.aQ q.U (q.D b) W) (aR T q.P (q.ζ b) q.U (q.D b) W) := by
  funext φ; rw [Fx, if_pos hl]

set_option maxHeartbeats 2000000 in
/-- **两组数据满足成对的一步估计的前提。** -/
theorem two (hodd : Odd L) (hB2 : E.B2) (hp : p.Ok E K_S) :
    ∃ C : ℝ, ∃ m : ℕ, ∃ η : ℝ, 0 < C ∧ ∀ (q : Dat E T p) (τ : ℝ), 0 < τ → C * q.δ * τ ≤ 1 →
      TwoHyp F p.n 0 τ p.Rr p.cP (2 ^ 10) q.P q.ζ (fun b x => E.loc x (cV q.U.g q.U.μ ((q.D b).C 0)))
        (fun b x => E.loc x (cV q.U.g q.U.μ (E.ct (q.D b)))) (fun b => Fx T q.P (q.ζ b) q.U (q.D b))
        (fun b => E.Kf q.U (q.D b)) (StepHyp.kX L p q.r) (Hw F q.ζ p.S η m) ∧
      ∀ l : Blk, |E0 T q.P (q.ζ true) q.U (q.D true) l - E0 T q.P (q.ζ false) q.U (q.D false) l| ≤ 1 / τ := by
  have hL := hodd.pos
  have hB := hp.B0
  have hA : 0 ≤ p.A ∨ IsEmpty (Dat E T p) := by
    by_cases h : Nonempty (Dat E T p)
    · obtain ⟨q⟩ := h
      exact Or.inl ((abs_nonneg _).trans (Good.A0 hp.g0 (q.h.good0 true)).2)
    · exact Or.inr (not_nonempty_iff.1 h)
  obtain ⟨C₁, m, η, hC₁, hη0, hη1, hηS, hall⟩ := StepHyp.PS_all (T := T) hL hB2 hp
  obtain ⟨CE, hCE, hE⟩ := E_diff (E := E) hp.g0 p.A p.n (Dg L)
  obtain ⟨MQ, hMQ, hQ⟩ := uaQ (T := T) hp
  obtain ⟨MR, hMR, hR⟩ := uaR (T := T) hL hB2 hp
  obtain ⟨ME, hME, hE0⟩ := uE0 (T := T) hL hB2 hp
  set Bf := MQ + MR + p.ω₄ + p.ω₁ with hBf
  have hω4 := hp.ω40
  have hω1 := hp.ω10
  have hBf0 : 0 ≤ Bf := by positivity
  have hDg : (0 : ℝ) < Dg L := by exact_mod_cast (Nat.two_pow_pos _).trans_le (two_pow_le_Dg L)
  obtain ⟨CF, hCF, hF⟩ := F_diff (E := E) hB2 hodd 0 (B := Bf) hp.g0 p.A p.n (by linarith [hp.R2] : 0 ≤ p.Rr) hDg hp.KS0
    hp.sob hBf0 hω4 hω1 (by rw [hBf]; linarith) (by rw [hBf]; linarith) hp.fsm
  set M := Mn E p + MQ + MR with hM
  have hMn := Mn_ge (E := E) hB
  have hM0 : 0 ≤ M := by linarith
  refine ⟨1 + C₁ + CE * M + CF * M + ME, m, η, by positivity, ?_⟩
  intro q τ hτ hτC
  have h := q.h
  have hδ := q.δn
  have hδτ : 0 ≤ q.δ * τ := mul_nonneg hδ hτ.le
  have n1 := mul_nonneg hC₁ hδτ
  have n2 := mul_nonneg (mul_nonneg hCE hM0) hδτ
  have n3 := mul_nonneg (mul_nonneg hCF hM0) hδτ
  have n4 := mul_nonneg hME hδτ
  have hsum : q.δ * τ + C₁ * (q.δ * τ) + CE * M * (q.δ * τ) + CF * M * (q.δ * τ) + ME * (q.δ * τ) ≤ 1 := by
    calc _ = (1 + C₁ + CE * M + CF * M + ME) * q.δ * τ := by ring
      _ ≤ 1 := hτC
  have t1 : C₁ * q.δ * τ ≤ 1 := by rw [mul_assoc]; linarith
  have t2 : CE * (M * q.δ) ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith
  have t3 : CF * (M * q.δ) ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith
  have t4 : ME * q.δ ≤ 1 / τ := by rw [le_div_iff₀ hτ, mul_assoc]; linarith
  have hA0 : 0 ≤ p.A := (abs_nonneg _).trans (Good.A0 hp.g0 (h.good0 true)).2
  have hPS := hall h hδ q.δ1 τ hτ t1
  have hneart : Near (M * q.δ) q.U.g q.U.μ (E.ct (q.D true)) q.U.g q.U.μ (E.ct (q.D false)) :=
    (h.neart hp hδ).mono (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hδ)
  have hck : ∀ l : Blk, l.lev = 1 → ((kids L {l}).card : ℝ) ≤ Dg L := by
    intro l _
    have h1 := card_kids_le (L := L) {l}
    rw [card_singleton, one_mul] at h1
    have h2 : (2 * L + 1) ^ 3 ≤ Dg L := by unfold Dg; omega
    exact_mod_cast h1.trans h2
  have hcs : ∀ l : Blk, ((sm L l).card : ℝ) ≤ Dg L := fun l => Nat.cast_le.2 (card_sm hL l)
  -- 抽取系数
  have hFco : ∀ b (l : Blk), l.lev = 1 → ∀ W, ∀ {ω₄ ω₁ : ℝ},
      ((∀ y ∈ cb l, |E.aQ q.U (q.D b) W y 0| ≤ ω₄) ∧
        ∀ x ∈ kids L {l}, |aR T q.P (q.ζ b) q.U (q.D b) W x 0| ≤ ω₄ ∧ |aR T q.P (q.ζ b) q.U (q.D b) W x 2| ≤ ω₁ ∧
        |aR T q.P (q.ζ b) q.U (q.D b) W x 3| ≤ ω₁ ∧ |aR T q.P (q.ζ b) q.U (q.D b) W x 4| ≤ ω₁) → 0 ≤ ω₁ →
      Fco (L := L) l (E.aQ q.U (q.D b) W) (aR T q.P (q.ζ b) q.U (q.D b) W) Bf ω₄ ω₁ := by
    intro b l _ W ω₄ ω₁ hw hω₁
    have z : ∀ y : E3, |E.aQ q.U (q.D b) W y 2| ≤ ω₁ ∧ |E.aQ q.U (q.D b) W y 3| ≤ ω₁ ∧ |E.aQ q.U (q.D b) W y 4| ≤ ω₁ := by
      intro y
      have h0 : |(0 : ℝ)| ≤ ω₁ := by rwa [abs_zero]
      exact ⟨h0, h0, h0⟩
    refine ⟨⟨fun i => aQ_meas q b W i, fun y _ i => ?_⟩, fun x _ i => ?_, hw.1, fun x hx => (hw.2 x hx).1, fun y _ => z y,
      fun x hx => (hw.2 x hx).2⟩
    · have h1 : |E.aQ q.U (q.D b) W y i| ≤ MQ := by cases b; exacts [(hQ q W y i).r, (hQ q W y i).l]
      exact h1.trans (by rw [hBf]; linarith)
    · have h1 : |aR T q.P (q.ζ b) q.U (q.D b) W x i| ≤ MR := by cases b; exacts [(hR q W x i).r, (hR q W x i).l]
      exact h1.trans (by rw [hBf]; linarith)
  have hFn : ∀ b W (l : Blk), F.NiceN p.n {l} (Fx T q.P (q.ζ b) q.U (q.D b) W l) := by
    intro b W l
    by_cases hl : l.lev = 1
    · rw [Fx_eq q b W hl]
      refine Fl_nice (E := E) hodd (j := 0) hl hBf0 (hFco b l hl W (ω₄ := Bf) (ω₁ := Bf) ⟨fun y _ => ?_, fun x _ => ?_⟩ hBf0) p.n
      · have h1 : |E.aQ q.U (q.D b) W y 0| ≤ MQ := by cases b; exacts [(hQ q W y 0).r, (hQ q W y 0).l]
        exact h1.trans (by rw [hBf]; linarith)
      · have h1 : ∀ i, |aR T q.P (q.ζ b) q.U (q.D b) W x i| ≤ Bf := fun i => by
          have : |aR T q.P (q.ζ b) q.U (q.D b) W x i| ≤ MR := by cases b; exacts [(hR q W x i).r, (hR q W x i).l]
          exact this.trans (by rw [hBf]; linarith)
        exact ⟨h1 0, h1 2, h1 3, h1 4⟩
    · have : Fx T q.P (q.ζ b) q.U (q.D b) W l = fun _ => 0 := by funext φ; rw [Fx, if_neg hl]
      rw [this]; exact Fld.NiceN.const _ _ 0
  have hVt : ∀ b (x : Blk), F.NiceN p.n {x} (E.loc x (cV q.U.g q.U.μ (E.ct (q.D b)))) := fun b x =>
    loc_nice hA0 ((h.goodt b).coef hp.g0 x) p.n
  have hV : ∀ b (x : Blk), F.NiceN p.n {x} (E.loc x (cV q.U.g q.U.μ ((q.D b).C 0))) := fun b x =>
    loc_nice hA0 ((h.good0 b).coef hp.g0 x) p.n
  refine ⟨?_, fun l => (hE0 q l).d.trans t4⟩
  refine
    { ζm := h.cou.ζm
      Km := fun b X => (h.hQ b X).nice.meas.add (h.Rnice X).meas
      Vm := fun b x => (hV b x).meas
      Vtn := hVt
      Fnn := hFn
      hk := fun X => add_nonneg (by split_ifs; exacts [hp.kQ0.le, le_rfl]) (h.r0 X)
      H0 := fun x ω φ => Hw_nonneg hη0.le _ _ _ _
      Hc := fun O ω => Hw_cvx hη0.le m O ω
      HI := fun O hO φ => h.cou.HI hη0.le hp.S0 m hηS O hO φ
      hK := fun X _ hX ω => ((hPS ω).1 X hX).2
      hP := fun x hx ω => (hPS ω).2 x hx
      hE := ?_
      hF := ?_ }
  · intro l hl Q hQk
    refine ⟨h.hE false l hl Q hQk, h.hE true l hl Q hQk, ⟨?_, fun φ f hf => ?_⟩⟩
    · exact (h.hE true l hl Q hQk).nice.sub (h.hE false l hl Q hQk).nice
    · have hfx : ∀ x ∈ Q, F.p x f ≤ 1 := fun x hx => by
        have h1 := F.p_up x f
        rw [up_of_kids hodd hl (hQk hx)] at h1
        exact h1.trans (hf l (mem_singleton_self l))
      have hQc : Q.card ≤ Dg L := by
        have h1 : (Q.card : ℝ) ≤ (kids L {l}).card := by exact_mod_cast card_le_card hQk
        exact_mod_cast h1.trans (hck l hl)
      refine (hE Q hQc _ _ _ _ _ _ _ (mul_nonneg hM0 hδ) (h.goodt true) (h.goodt false) hneart φ f hfx).trans (t2.trans ?_)
      exact div_le_div_of_nonneg_right (by norm_num) hτ.le
  · intro l hl z hz φ f hf
    have hf' : ∀ x ∈ ({l} : Finset Blk), F.p x f ≤ 1 := fun x hx => by rw [mem_singleton.1 hx]; exact hf
    have hsm : ∀ b, ContDiff ℝ p.n (fun s : ℝ => Complex.exp (((-∑ x ∈ kids L {l},
        E.loc x (cV q.U.g q.U.μ (E.ct (q.D b))) (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, z W * ((Fx T q.P (q.ζ b) q.U (q.D b) W l (φ + s • f) : ℝ) : ℂ))) := by
      intro b
      have h1 : F.NiceN p.n {l} fun φ => -∑ x ∈ kids L {l}, E.loc x (cV q.U.g q.U.μ (E.ct (q.D b))) φ :=
        (Fld.NiceN.sum _ fun x hx => (hVt b x).up fun y hy => by
          rw [mem_singleton.1 hy, up_of_kids hodd hl hx]; exact mem_singleton_self l).neg
      exact ((h1.sm φ f).add (ContDiff.sum fun W _ => contDiff_const.mul ((hFn b W l).sm φ f))).cexp
    have hex : ∀ b, (fun s : ℝ => Complex.exp (((-∑ x ∈ kids L {l},
        E.loc x (cV q.U.g q.U.μ (E.ct (q.D b))) (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, z W * ((Fx T q.P (q.ζ b) q.U (q.D b) W l (φ + s • f) : ℝ) : ℂ))) =
        fun s : ℝ => Complex.exp (E.expo l q.U.g q.U.μ (E.ct (q.D b)) (E.aQ q.U (q.D b)) (aR T q.P (q.ζ b) q.U (q.D b)) z
          (φ + s • f)) := by
      intro b; funext s; simp only [Fx_eq q b _ hl, expo]
    have hG := (F.G_pos l φ).le
    refine ⟨hsm false, hsm true, by rw [hex false]; exact h.hF false l hl z hz φ f hf,
      by rw [hex true]; exact h.hF true l hl z hz φ f hf, ?_⟩
    have e1 : (fun s : ℝ => Complex.exp (((-∑ x ∈ kids L {l},
        E.loc x (cV q.U.g q.U.μ (E.ct (q.D true))) (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, z W * ((Fx T q.P (q.ζ true) q.U (q.D true) W l (φ + s • f) : ℝ) : ℂ)) -
        Complex.exp (((-∑ x ∈ kids L {l},
        E.loc x (cV q.U.g q.U.μ (E.ct (q.D false))) (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, z W * ((Fx T q.P (q.ζ false) q.U (q.D false) W l (φ + s • f) : ℝ) : ℂ))) =
        fun s : ℝ => Complex.exp (E.expo l q.U.g q.U.μ (E.ct (q.D true)) (E.aQ q.U (q.D true)) (aR T q.P (q.ζ true) q.U (q.D true)) z
          (φ + s • f)) - Complex.exp (E.expo l q.U.g q.U.μ (E.ct (q.D false)) (E.aQ q.U (q.D false))
            (aR T q.P (q.ζ false) q.U (q.D false)) z (φ + s • f)) := by
      funext s; rw [← congrFun (hex true) s, ← congrFun (hex false) s]
    show Jn p.n (fun s : ℝ => _ - _) 0 ≤ _
    rw [e1]
    have h1 := hF l hl (hck l hl) (hcs l) _ _ _ _ _ _ (M * q.δ) (mul_nonneg hM0 hδ) (h.goodt true) (h.goodt false) hneart
      (E.aQ q.U (q.D true)) (E.aQ q.U (q.D false)) (aR T q.P (q.ζ true) q.U (q.D true)) (aR T q.P (q.ζ false) q.U (q.D false))
      (fun W hW => hFco true l hl W (h.hω true l hl W hW) hω1) (fun W hW => hFco false l hl W (h.hω false l hl W hW) hω1)
      (fun W _ y _ i => (hQ q W y i).d.trans (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hδ))
      (fun W _ x _ i => (hR q W x i).d.trans (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hδ)) z hz φ f hf
    refine h1.trans ((mul_le_mul_of_nonneg_right t3 hG).trans ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hτ.le

end Dat

end

end Flow

end ConformalPhi4
