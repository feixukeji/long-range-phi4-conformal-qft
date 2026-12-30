/-
较低的水平的最粗的场由较高水平的最粗的场与中间各层的噪声控制。
-/
import ConformalPhi4.GloV

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma bn_add {Δ : ℝ} {n : ℕ} {t : ℝ} (ht : 0 < t) (z : E3) (A B : Sm) : bn Δ n t z (A + B) ≤ bn Δ n t z A + bn Δ n t z B := by
  unfold bn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
  have hc : ∀ B : Sm, HasCompactSupport (ml (cutP t z) B : E3 → ℝ) := fun B => HasCompactSupport.mul_right (cutP_cpt ht z)
  have hf : ∀ B, Nl l (ml (cutP t z) B) ≠ ⊤ := fun B => Nl_fin (hc B) l
  rw [← ENNReal.toReal_add (hf A) (hf B)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf A, hf B⟩) ?_
  unfold Nl
  have e : ml (cutP t z) (A + B) = ml (cutP t z) A + ml (cutP t z) B := by
    ext x; show (cutP t z : E3 → ℝ) x * ((A : E3 → ℝ) x + (B : E3 → ℝ) x) = _ * _ + _ * _; ring
  rw [e, map_add, ← lintegral_add_left (sm_m _).enorm]
  exact lintegral_mono fun x => enorm_add_le _ _

lemma bn_zero {Δ : ℝ} {n : ℕ} {t : ℝ} (z : E3) : bn Δ n t z 0 = 0 := by
  unfold bn
  refine Finset.sum_eq_zero fun l _ => ?_
  have e : ml (cutP t z) 0 = 0 := by ext x; show (cutP t z : E3 → ℝ) x * 0 = 0; ring
  have : Nl l (ml (cutP t z) 0) = 0 := by
    rw [e]; unfold Nl; rw [map_zero]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    show ‖(0 : ℝ)‖ₑ = 0; simp
  rw [this]; simp

lemma bn_sum {Δ : ℝ} {n : ℕ} {t : ℝ} (ht : 0 < t) (z : E3) {ι : Type*} (S : Finset ι) (A : ι → Sm) : bn Δ n t z (∑ i ∈ S, A i) ≤ ∑ i ∈ S, bn Δ n t z (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bn_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (bn_add ht z _ _).trans (add_le_add le_rfl ih)

/-- 一个胞腔的噪声的场在较小的尺度上的范数。 -/
lemma bn_Ic (s : SD) (c : Blk) (ξ : Xc) {t : ℝ} (ht : 0 < t) (htc : t ≤ (s.L : ℝ) ^ c.lev) (z : E3) :
    bn s.D.Δ (s.N + 2) t z (s.D.Ic s.L c ξ) ≤ √(c0 s) * s.D.om s.L (s.N + 5) c ξ ∧ ((∀ x ∈ bx2 t z, x ∉ Bc s.L c) → bn s.D.Δ (s.N + 2) t z (s.D.Ic s.L c ξ) = 0) := by
  obtain ⟨hC0, hC⟩ := (bn_sob s.D (s.N + 2)).choose_spec
  set C := (bn_sob s.D (s.N + 2)).choose with hCd
  have hΔ0 : 0 ≤ s.D.Δ := by linarith [s.Δ1]
  have hu : 0 < (s.L : ℝ) ^ c.lev := by have := s.L0; positivity
  have ho := s.D.om_nonneg (L := s.L) (s.N + 5) c ξ
  constructor
  · have h1 : ∀ y, sq2 s.D (s.N + 5) t (s.D.Ic s.L c ξ) y ≤ (wds (s.N + 5)).card * s.D.om s.L (s.N + 5) c ξ ^ 2 := fun y => by
      unfold sq2
      refine (Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
      have h2 := s.D.om_bd s.odd.pos (s.N + 5) c ξ l (mem_wds.1 hl) y (mem_univ _)
      rw [← sq_abs, abs_mul, abs_of_pos (s.D.lm_pos ht l)]
      refine pow_le_pow_left₀ (mul_nonneg (s.D.lm_pos ht l).le (abs_nonneg _)) ?_ 2
      have h3 : s.D.lm ((s.L : ℝ) ^ c.lev) l * (((s.L : ℝ) ^ c.lev) ^ (-s.D.Δ) * ((s.L : ℝ) ^ c.lev)⁻¹ ^ l.length) = 1 := by
        rw [lm, inv_pow, ← Real.rpow_natCast ((s.L : ℝ) ^ c.lev) l.length, ← Real.rpow_neg hu.le, ← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_zero ((s.L : ℝ) ^ c.lev)]; congr 1; ring
      calc _ ≤ s.D.lm ((s.L : ℝ) ^ c.lev) l * (((s.L : ℝ) ^ c.lev) ^ (-s.D.Δ) * s.D.om s.L (s.N + 5) c ξ * ((s.L : ℝ) ^ c.lev)⁻¹ ^ l.length) :=
            mul_le_mul (s.D.lm_mono ht htc hΔ0 l) h2 (abs_nonneg _) (s.D.lm_pos hu l).le
        _ = s.D.lm ((s.L : ℝ) ^ c.lev) l * (((s.L : ℝ) ^ c.lev) ^ (-s.D.Δ) * ((s.L : ℝ) ^ c.lev)⁻¹ ^ l.length) * s.D.om s.L (s.N + 5) c ξ := by ring
        _ = _ := by rw [h3, one_mul]
    have h2 := hC t ht z (s.D.Ic s.L c ξ)
    have h3 : ∫⁻ y in bx2 t z, ENNReal.ofReal (sq2 s.D (s.N + 5) t (s.D.Ic s.L c ξ) y) ≤ ENNReal.ofReal ((wds (s.N + 5)).card * s.D.om s.L (s.N + 5) c ξ ^ 2) * ENNReal.ofReal (64 * t ^ 3) := by
      rw [← bx2_vol ht z, ← setLIntegral_const]
      exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h1 y)
    have h4 := h2.trans (mul_le_mul_right h3 _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have h5 : bn s.D.Δ (s.N + 2) t z (s.D.Ic s.L c ξ) ^ 2 ≤ (√(c0 s) * s.D.om s.L (s.N + 5) c ξ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (c0_pos s).le]
      refine h4.trans (le_of_eq ?_)
      rw [c0, ← hCd]; field_simp
    exact (pow_le_pow_iff_left₀ (bn_nonneg ht.le _ _) (mul_nonneg (Real.sqrt_nonneg _) ho) two_ne_zero).1 h5
  · intro h
    have h1 : ∀ y ∈ bx2 t z, sq2 s.D (s.N + 5) t (s.D.Ic s.L c ξ) y = 0 := fun y hy => by
      unfold sq2
      refine Finset.sum_eq_zero fun l _ => ?_
      have hU : IsOpen (Bc s.L c)ᶜ := (Bc_cpt c).isClosed.isOpen_compl
      have h2 := pw_loc hU (f := s.D.Ic s.L c ξ) (fun x hx => s.D.Ic_supp s.odd.pos c ξ hx) l y (h y hy)
      rw [h2]; ring
    have h2 := hC t ht z (s.D.Ic s.L c ξ)
    have h3 : ∫⁻ y in bx2 t z, ENNReal.ofReal (sq2 s.D (s.N + 5) t (s.D.Ic s.L c ξ) y) = 0 := by
      rw [setLIntegral_congr_fun (bx2_meas t z) (g := fun _ => 0) fun y hy => by dsimp only; rw [h1 y hy, ENNReal.ofReal_zero], lintegral_zero]
    rw [h3, mul_zero] at h2
    have h4 := ENNReal.ofReal_eq_zero.1 (le_antisymm h2 bot_le)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))

namespace Md

open Classical in
section

variable {m : Md} {J J' : ℕ}

variable (m J J') in
/-- 层在 `J'` 与 `J` 之间、支集在 `z` 附近的胞腔。 -/
noncomputable def NB (z : Pos) : Finset m.C := Finset.univ.filter fun c => (J' < c.1.lev ∧ c.1.lev ≤ J) ∧ ∀ i, |ctr m.s.L c.1 i - z i| ≤ (m.s.L : ℤ) ^ (c.1.lev + 1)

/-- 场的分解。 -/
lemma bJ_dec (h : J' ≤ J) (u : m.Om) : m.bJ J' u = m.bJ J u + ∑ c ∈ Finset.univ.filter (fun c : m.C => J' < c.1.lev ∧ c.1.lev ≤ J), m.s.D.Ic m.s.L c.1 (u.1 c).1 := by
  unfold bJ
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  · refine Finset.disjoint_filter.2 fun c _ h1 h2 => h1 h2.2

/-- **较低的水平的最粗的场的范数。** -/
theorem bJ_low (h : J' ≤ J) (z : Pos) (u : m.Om) :
    bn m.s.D.Δ (m.s.N + 2) ((m.s.L : ℝ) ^ J') (fun i => (z i : ℝ)) (m.bJ J' u) ≤ bn m.s.D.Δ (m.s.N + 2) ((m.s.L : ℝ) ^ J') (fun i => (z i : ℝ)) (m.bJ J u) +
      √(c0 m.s) * ∑ c ∈ m.NB J J' z, m.s.D.om m.s.L (m.s.N + 5) c.1 (u.1 c).1 := by
  have hL1 := m.s.L1; have hL0 := m.s.L0
  have ht : 0 < (m.s.L : ℝ) ^ J' := by positivity
  rw [bJ_dec h]
  refine (bn_add ht _ _ _).trans (add_le_add le_rfl ((bn_sum ht _ _ _).trans ?_))
  rw [Finset.mul_sum]
  have hsub : m.NB J J' z ⊆ Finset.univ.filter (fun c : m.C => J' < c.1.lev ∧ c.1.lev ≤ J) := fun c hc =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.1⟩
  rw [← Finset.sum_subset hsub fun c hc hcn => ?_]
  · refine Finset.sum_le_sum fun c hc => ?_
    have h1 := (Finset.mem_filter.1 hc).2.1
    exact (bn_Ic m.s c.1 _ ht (pow_le_pow_right₀ hL1.le h1.1.le) _).1
  · have h1 := (Finset.mem_filter.1 hc).2
    have hle : (m.s.L : ℝ) ^ J' ≤ (m.s.L : ℝ) ^ c.1.lev := pow_le_pow_right₀ hL1.le h1.1.le
    refine (bn_Ic m.s c.1 _ ht hle _).2 fun x hx hxB => hcn ?_
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun i => ?_⟩
    have h2 := Set.mem_pi.1 hx i (mem_univ _); have h3 := Set.mem_pi.1 hxB i (mem_univ _)
    have h4 := Rc_le (L := m.s.L) (L3 m.s) c.1.lev
    have h5 : (180 : ℝ) ≤ m.s.L := by exact_mod_cast m.s.large
    have hu : 0 < (m.s.L : ℝ) ^ c.1.lev := by positivity
    have h6 : |((ctr m.s.L c.1 i : ℤ) : ℝ) - z i| ≤ (m.s.L : ℝ) ^ (c.1.lev + 1) := by
      rw [pow_succ]
      have h7 : 4 * (m.s.L : ℝ) ^ c.1.lev ≤ (m.s.L : ℝ) ^ c.1.lev * m.s.L := by nlinarith
      have h8 : 2 * Rc m.s.L c.1.lev ≤ (m.s.L : ℝ) ^ c.1.lev * m.s.L := by linarith
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    exact_mod_cast h6

/-- 附近的胞腔的个数。 -/
lemma NB_card (z : Pos) : ((m.NB J J' z).card : ℝ) ≤ J * (2 * (m.s.L : ℝ) + 1) ^ 3 := by
  have hLp : (0 : ℤ) < m.s.L := by exact_mod_cast m.s.odd.pos
  set F : Finset (ℕ × Pos) := (Finset.Ioc 0 J).biUnion fun i => (Fintype.piFinset fun k : Fin 3 => Finset.Icc (z k / (m.s.L : ℤ) ^ i - m.s.L) (z k / (m.s.L : ℤ) ^ i + m.s.L)).image fun a => (i, a) with hF
  have h1 : (m.NB J J' z).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun c => (c.1.lev, c.1.pos)) (fun c hc => ?_) fun c _ c' _ h => ?_
    · obtain ⟨⟨a1, a2⟩, a3⟩ := (Finset.mem_filter.1 hc).2
      refine Finset.mem_biUnion.2 ⟨c.1.lev, Finset.mem_Ioc.2 ⟨by omega, a2⟩, Finset.mem_image.2 ⟨c.1.pos, ?_, rfl⟩⟩
      refine Fintype.mem_piFinset.2 fun k => ?_
      have hp : (0 : ℤ) < (m.s.L : ℤ) ^ c.1.lev := by positivity
      have a4 := abs_le.1 (a3 k)
      have a5 := Int.mul_ediv_self_le (x := z k) hp.ne'
      have a6 := Int.lt_mul_ediv_self_add (x := z k) hp
      set w := z k / (m.s.L : ℤ) ^ c.1.lev
      have a7 : ctr m.s.L c.1 k = (m.s.L : ℤ) ^ c.1.lev * c.1.pos k := rfl
      rw [a7, pow_succ] at a4
      rw [Finset.mem_Icc]
      constructor
      · by_contra hc; push Not at hc
        have : (m.s.L : ℤ) ^ c.1.lev * (c.1.pos k + 1) ≤ (m.s.L : ℤ) ^ c.1.lev * (w - m.s.L) := mul_le_mul_of_nonneg_left (by omega) hp.le
        linarith [a4.1]
      · by_contra hc; push Not at hc
        have : (m.s.L : ℤ) ^ c.1.lev * (w + m.s.L + 1) ≤ (m.s.L : ℤ) ^ c.1.lev * c.1.pos k := mul_le_mul_of_nonneg_left (by omega) hp.le
        linarith [a4.2]
    · have h2 : c.1.lev = c'.1.lev := congrArg Prod.fst h
      have h3 : c.1.pos = c'.1.pos := congrArg Prod.snd h
      exact Subtype.ext (Blk.ext h2 h3)
  have h2 : (F.card : ℝ) ≤ J * (2 * (m.s.L : ℝ) + 1) ^ 3 := by
    have h3 : F.card ≤ ∑ i ∈ Finset.Ioc 0 J, (2 * m.s.L + 1) ^ 3 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (le_of_eq ?_))
      rw [Fintype.card_piFinset]
      have : ∀ k : Fin 3, (Finset.Icc (z k / (m.s.L : ℤ) ^ i - m.s.L) (z k / (m.s.L : ℤ) ^ i + m.s.L)).card = 2 * m.s.L + 1 := fun k => by rw [Int.card_Icc]; omega
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul, Nat.sub_zero] at h3
    exact_mod_cast h3
  exact le_trans (by exact_mod_cast h1) h2

end

end Md

end FC

end Flow

end ConformalPhi4
