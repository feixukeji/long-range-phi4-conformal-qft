/-
每一层的具体涨落场：由胞腔的白噪声产生，满足抽象接口 `Noise`。
-/
import ConformalPhi4.Mdl
import ConformalPhi4.FieldCInst
import ConformalPhi4.VarFlow
import ConformalPhi4.InsIter

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal Tiling ConformalPhi4.Lattice

lemma stdγ_neg : (stdγ ℕ).map (fun x => -x) = stdγ ℕ := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => gaussianReal 0 1) (f := fun _ x => -x) fun _ => measurable_neg
  have h2 : ∀ _ : ℕ, (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := fun _ => by rw [gaussianReal_map_neg, neg_zero]
  exact h.trans (congrArg Measure.infinitePi (funext h2))

lemma sub_iter {L : ℕ} (hL : Odd L) (x : Blk) : ∀ n, ((up (L := L))^[n] x).lev = x.lev + n ∧ Sub L x ((up (L := L))^[n] x)
  | 0 => ⟨rfl, sub_refl x⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := sub_iter hL x n
    rw [Function.iterate_succ_apply']
    refine ⟨by show _ + 1 = _; rw [h1]; ring, fun k => ?_⟩
    have h3 := sub_up hL ((up (L := L))^[n] x) k
    have h4 := h2 k
    have h5 := abs_sub_le (ctr L x k) (ctr L ((up (L := L))^[n] x) k) (ctr L (up (L := L) ((up (L := L))^[n] x)) k)
    linarith

variable (D : CD) (P : CPar) {L : ℕ}

/-- 场在块上不为零时，块碰到支集。 -/
lemma pn_ne {x : Blk} {f : Sm} {R : Set E3} (hR : IsClosed R) (hf : ∀ y ∉ R, (f : E3 → ℝ) y = 0) (hL : 0 < L) (h : pn P L x f ≠ 0) :
    ∃ y ∈ R, ∀ k, |y k - ctr L x k| ≤ (L : ℝ) ^ x.lev / 2 := by
  by_contra hc
  push Not at hc
  apply h
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hq : (0 : ℝ) < (L : ℝ) ^ x.lev := by positivity
  rw [pn_apply]
  refine mul_eq_zero_of_right _ (le_antisymm (C2_le _ le_rfl fun α _ y hy => ?_) (apply_nonneg _ _))
  rw [mem_cube] at hy
  have h1 : (L : ℝ) ^ x.lev • y ∉ R := fun h2 => by
    obtain ⟨k, hk⟩ := hc _ h2
    have h3 := hy k
    have e : ((L : ℝ) ^ x.lev • y) k - ctr L x k = (L : ℝ) ^ x.lev * (y k - x.pos k) := by
      simp only [ctr, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e, abs_mul, abs_of_pos hq] at hk
    nlinarith
  have hU : IsOpen {y : E3 | (L : ℝ) ^ x.lev • y ∈ Rᶜ} := hR.isOpen_compl.preimage (continuous_const_smul _)
  have h2 := pa_loc hU α (φ := lv P L x.lev f) (fun z hz => by rw [lv_apply, hf _ hz, mul_zero]) y h1
  rw [h2, abs_zero]

open Classical in
/-- 胞腔影响的块。 -/
noncomputable def bsn (L i : ℕ) (a : Pos) : Finset Blk := (box a (L / 4 + 4 : ℕ)).image (Blk.mk i)

lemma mem_bsn {i : ℕ} {a : Pos} {b : Blk} : b ∈ bsn L i a ↔ b.lev = i ∧ ∀ k, |b.pos k - a k| ≤ (L / 4 + 4 : ℕ) := by
  simp only [bsn, Finset.mem_image, mem_box]
  constructor
  · rintro ⟨c, h, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨b.pos, h2, Blk.ext h1.symm rfl⟩

open Classical in
/-- **第 `i` 层的涨落场。** -/
noncomputable def Nz (hL : Odd L) (h180 : 180 ≤ L) (i : ℕ) : Noise (fld P L hL) i where
  C := Pos
  Ω := Pos → Xc
  P := Measure.infinitePi fun _ => stdγ ℕ
  bs a := bsn L i a
  nr b := if b.lev = i then box b.pos (L / 4 + 4 : ℕ) else ∅
  mem_nr b c := by
    rw [mem_bsn]
    split_ifs with h
    · rw [mem_box]; exact ⟨fun h1 => ⟨h, fun k => by rw [abs_sub_comm]; exact h1 k⟩, fun h1 k => by rw [abs_sub_comm]; exact h1.2 k⟩
    · simp [h]
  ζ a u := D.Ic L ⟨i, a⟩ (u a)
  meas a := (D.Ic_meas _).comp (measurable_pi_apply a)
  indep := iIndepFun_infinitePi (X := fun a : Pos => D.Ic L ⟨i, a⟩) fun a => D.Ic_meas _
  symm a := by
    have hm : Measurable fun u : Pos → Xc => u a := measurable_pi_apply a
    have h1 : (Measure.infinitePi fun _ : Pos => stdγ ℕ).map (fun u => u a) = stdγ ℕ := (measurePreserving_eval_infinitePi (fun _ : Pos => stdγ ℕ) a).map_eq
    have e1 : (fun u : Pos → Xc => D.Ic L ⟨i, a⟩ (u a)) = D.Ic L ⟨i, a⟩ ∘ fun u => u a := rfl
    have e2 : (fun u : Pos → Xc => -D.Ic L ⟨i, a⟩ (u a)) = (D.Ic L ⟨i, a⟩ ∘ fun x => -x) ∘ fun u => u a := by
      funext u; exact ((D.GG L ⟨i, a⟩).I_neg (u a)).symm
    rw [e1, e2, ← Measure.map_map (D.Ic_meas _) hm, ← Measure.map_map ((D.Ic_meas _).comp measurable_neg) hm, h1,
      ← Measure.map_map (D.Ic_meas _) measurable_neg, stdγ_neg]
  supp a u x hx h := by
    have hL0 := hL.pos
    obtain ⟨y, h1, h2⟩ := pn_ne P (CD.Bc_cpt (L := L) ⟨i, a⟩).isClosed (fun y hy => D.Ic_supp hL0 ⟨i, a⟩ (u a) hy) hL0 h
    obtain ⟨h3, h4⟩ := sub_iter hL x (i - x.lev)
    have h5 : ((up (L := L))^[i - x.lev] x).lev = i := by rw [h3]; omega
    rw [mem_bsn]
    refine ⟨h5, fun k => ?_⟩
    set b := (up (L := L))^[i - x.lev] x with hb
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
    have hq : (0 : ℝ) < (L : ℝ) ^ i := by positivity
    have hq1 : (1 : ℝ) ≤ (L : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hL0)
    have h6 := h4 k
    have h6' : 2 * |((ctr L x k : ℤ) : ℝ) - (ctr L b k : ℤ)| ≤ (L : ℝ) ^ i - (L : ℝ) ^ x.lev := by
      have : ((2 * |ctr L x k - ctr L b k| : ℤ) : ℝ) ≤ ((side L b - side L x : ℤ) : ℝ) := by exact_mod_cast h6
      simp only [side, h5] at this; push_cast at this; exact this
    have h7 : |y k - ctr L ⟨i, a⟩ k| ≤ CD.Rc L i := by
      have := h1 k (mem_univ k); rw [mem_Icc] at this; rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have h8 := h2 k
    have h9 : |((ctr L b k : ℤ) : ℝ) - ctr L ⟨i, a⟩ k| ≤ (L : ℝ) ^ i + (L : ℝ) ^ (i + 1) / 4 + 1 / 16 := by
      have a1 := abs_sub_le ((ctr L b k : ℤ) : ℝ) (ctr L x k) (ctr L ⟨i, a⟩ k)
      have a2 := abs_sub_le ((ctr L x k : ℤ) : ℝ) (y k) (ctr L ⟨i, a⟩ k)
      rw [abs_sub_comm ((ctr L b k : ℤ) : ℝ) (ctr L x k)] at a1
      rw [abs_sub_comm ((ctr L x k : ℤ) : ℝ) (y k)] at a2
      unfold CD.Rc at h7
      linarith
    have h10 : ((ctr L b k : ℤ) : ℝ) - ctr L ⟨i, a⟩ k = (L : ℝ) ^ i * ((b.pos k : ℝ) - a k) := by simp only [ctr, h5]; push_cast; ring
    rw [h10, abs_mul, abs_of_pos hq] at h9
    have h11 : |(b.pos k : ℝ) - a k| ≤ L / 4 + 2 := by
      by_contra h12; push Not at h12
      have : (L : ℝ) ^ (i + 1) = (L : ℝ) ^ i * L := pow_succ _ _
      nlinarith
    have h12 : (L : ℝ) / 4 + 2 ≤ ((L / 4 + 4 : ℕ) : ℝ) := by
      have : (L : ℝ) < 4 * ((L / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : L < 4 * (L / 4) + 4)
      push_cast; linarith
    have h13 : ((|b.pos k - a k| : ℤ) : ℝ) ≤ (((L / 4 + 4 : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast, Int.cast_abs, Int.cast_sub]; linarith
    exact Int.cast_le.1 h13
  lev a b hb := (mem_bsn.1 hb).1
  range a b hb b' hb' := by
    obtain ⟨h1, h2⟩ := mem_bsn.1 hb
    obtain ⟨h3, h4⟩ := mem_bsn.1 hb'
    have e1 : up (L := L) b = ⟨i + 1, par L b.pos⟩ := Blk.ext (by show b.lev + 1 = _; rw [h1]) rfl
    have e2 : up (L := L) b' = ⟨i + 1, par L b'.pos⟩ := Blk.ext (by show b'.lev + 1 = _; rw [h3]) rfl
    rw [e1, e2, tch_same hL.pos]
    intro k
    refine par_near (by have := hL.pos; exact_mod_cast this) ?_
    have h5 := h2 k; have h6 := h4 k
    have h7 := abs_sub_le (b.pos k) (a k) (b'.pos k)
    rw [abs_sub_comm (a k)] at h7
    have h8 : 2 * ((L / 4 + 4 : ℕ) : ℤ) ≤ (L : ℤ) - 1 := by omega
    linarith

end FC

end Flow

end ConformalPhi4
