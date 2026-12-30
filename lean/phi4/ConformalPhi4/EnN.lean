/-
命题 15.10：块数的界，逐点。
-/
import ConformalPhi4.EnB2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {b : Sm} {K : SD.Cut s} {z : Pos} {ρ ρ' : ℕ} {σ : (s.alg b).C → Yc}

/-- `L^J`-块的个数。 -/
noncomputable def nJ (s : SD) (ρ : ℕ) : ℝ := (2 * ρ / (s.L : ℝ) ^ s.J + 1) ^ 3

lemma nJ_nonneg (ρ : ℕ) : 0 ≤ nJ s ρ := by have := s.L0; unfold nJ; positivity

lemma InR_mono {Q : Blk} (h : ρ ≤ ρ') (hQ : InR s.L z ρ Q) : InR s.L z ρ' Q := fun k => (hQ k).trans (by exact_mod_cast h)

lemma top_card (F : Finset Blk) (h1 : ∀ x ∈ F, x.lev = s.J) (h2 : ∀ x ∈ F, InR s.L z ρ x) : (F.card : ℝ) ≤ nJ s ρ := by
  have hinj : Set.InjOn (fun x : Blk => x.pos) F := fun x hx y hy h => Blk.ext (by rw [h1 x hx, h1 y hy]) h
  rw [← Finset.card_image_of_injOn hinj]
  have hq := s.t0
  refine (card_pos (y := fun k => (z k : ℝ)) hq (Nat.cast_nonneg ρ) _ fun a ha k => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  have h3 := InR_real (h2 x hx) k
  rwa [SD.ctr_top (h1 x hx)] at h3

/-- 附近有坏块的块。 -/
lemma near_bad_card (F : Finset Blk) (h1 : ∀ x ∈ F, x.lev ≤ s.J) (h2 : ∀ x ∈ F, InR s.L z ρ x) (hρ : ρ + s.L ^ (s.J + 1) ≤ ρ')
    (h3 : ∀ x ∈ F, x.lev < s.J → ∃ a : Pos, a ∉ Ωf (St b K) σ (x.lev + 1) ∧ ∀ k, |x.pos k - s.L * a k| ≤ s.L) :
    (F.card : ℝ) ≤ (s.L : ℝ) ^ 6 * (xR (St b K) σ z ρ' : ℝ) + nJ s ρ := by
  have hL : (0 : ℤ) < s.L := by exact_mod_cast s.odd.pos
  have hL3 := s.large
  have e : F.card = (F.filter fun x => x.lev < s.J).card + (F.filter fun x => ¬ x.lev < s.J).card := (Finset.card_filter_add_card_filter_not _).symm
  have t1 : ((F.filter fun x => ¬ x.lev < s.J).card : ℝ) ≤ nJ s ρ := top_card _ (fun x hx => by
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hx; have := h1 x h4; omega) fun x hx => h2 x (Finset.mem_filter.1 hx).1
  have t2 : (F.filter fun x => x.lev < s.J).card ≤ s.L ^ 6 * xR (St b K) σ z ρ' := by
    have h4 : (F.filter fun x => x.lev < s.J).card = ∑ j ∈ Finset.Icc 1 s.J, (F.filter fun x => x.lev + 1 = j).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Blk => x.lev + 1) (t := Finset.Icc 1 s.J) fun x hx => by
        have := (Finset.mem_filter.1 hx).2; exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 x.lev, this⟩)]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; ext x
      simp only [Finset.mem_filter]
      have := Finset.mem_Icc.1 hj
      constructor
      · rintro ⟨⟨h5, _⟩, h6⟩; exact ⟨h5, h6⟩
      · rintro ⟨h5, h6⟩; exact ⟨⟨h5, by omega⟩, h6⟩
    rw [h4, xR, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    have h5 : ∀ x : Blk, ∃ a : Pos, x ∈ F → x.lev + 1 = j → a ∉ Ωf (St b K) σ (x.lev + 1) ∧ ∀ k, |x.pos k - s.L * a k| ≤ s.L := fun x => by
      by_cases h : x ∈ F ∧ x.lev + 1 = j
      · obtain ⟨a, ha⟩ := h3 x h.1 (by have := h.2; have : j ≤ s.J := hj2; omega)
        exact ⟨a, fun _ _ => ha⟩
      · exact ⟨0, fun h6 h7 => absurd ⟨h6, h7⟩ h⟩
    choose f hf using h5
    refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun x hx => ?_) _ fun a _ => ?_
    · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hx
      obtain ⟨h8, h9⟩ := hf x h6 h7
      refine Finset.mem_filter.2 ⟨(mem_bxP s.odd.pos).2 fun k => ?_, by rw [h7] at h8; exact h8⟩
      have g1 := h2 x h6 k
      have g2 : ctr s.L x k - ctr s.L ⟨j, f x⟩ k = (s.L : ℤ) ^ x.lev * (x.pos k - s.L * f x k) := by
        simp only [ctr]; rw [← h7, pow_succ]; ring
      have g3 : |ctr s.L x k - ctr s.L ⟨j, f x⟩ k| ≤ (s.L : ℤ) ^ (s.J + 1) := by
        rw [g2, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (s.L : ℤ) ^ x.lev)]
        calc _ ≤ (s.L : ℤ) ^ x.lev * s.L := mul_le_mul_of_nonneg_left (h9 k) (by positivity)
          _ = (s.L : ℤ) ^ (x.lev + 1) := (pow_succ _ _).symm
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have : j ≤ s.J := hj2; omega)
      have g4 := abs_sub_le (ctr s.L ⟨j, f x⟩ k) (ctr s.L x k) (z k)
      rw [abs_sub_comm (ctr s.L ⟨j, f x⟩ k) (ctr s.L x k)] at g4
      have g5 : (ρ : ℤ) + (s.L : ℤ) ^ (s.J + 1) ≤ ρ' := by exact_mod_cast hρ
      show |ctr s.L ⟨j, f x⟩ k - z k| ≤ _
      linarith
    · -- 纤维
      set G := (F.filter fun x => x.lev + 1 = j).filter fun x => f x = a with hG
      have hinj : Set.InjOn (fun x : Blk => x.pos) G := fun x hx y hy h => Blk.ext (by
        have h6 := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1).2
        have h7 := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1).2
        omega) h
      rw [← Finset.card_image_of_injOn hinj]
      have hsub : G.image (fun x : Blk => x.pos) ⊆ Fintype.piFinset fun k => Finset.Icc ((s.L : ℤ) * a k - s.L) ((s.L : ℤ) * a k + s.L) := fun p hp => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hx
        obtain ⟨h8, h9⟩ := Finset.mem_filter.1 h6
        refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
        have := abs_le.1 ((hf x h8 h9).2 k)
        rw [h7] at this
        constructor <;> linarith [this.1, this.2]
      refine (Finset.card_le_card hsub).trans ?_
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc]
      rw [Finset.prod_congr rfl fun k _ => show ((s.L : ℤ) * a k + s.L + 1 - ((s.L : ℤ) * a k - s.L)).toNat = 2 * s.L + 1 by omega]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show s.L ^ 6 = (s.L ^ 2) ^ 3 by ring]
      refine Nat.pow_le_pow_left ?_ 3
      nlinarith
  have t2' : ((F.filter fun x => x.lev < s.J).card : ℝ) ≤ (s.L : ℝ) ^ 6 * (xR (St b K) σ z ρ' : ℝ) := by exact_mod_cast t2
  rw [e]; push_cast; linarith

/-- 终块的个数。 -/
theorem tt_bd (hρ : ρ + s.L ^ (s.J + 1) ≤ ρ') : tt b K (InR s.L z ρ) σ ≤ (s.L : ℝ) ^ 6 * (xR (St b K) σ z ρ' : ℝ) + nJ s ρ := by
  refine near_bad_card _ (fun x hx => (mem_fin'.1 (Finset.mem_filter.1 hx).1).1) (fun x hx => (Finset.mem_filter.1 hx).2) hρ fun x hx _ => ?_
  refine ⟨par s.L x.pos, (mem_fin'.1 (Finset.mem_filter.1 hx).1).2.2, fun k => ?_⟩
  have := par_bound s.odd (x.pos k)
  have h2 := abs_nonneg (x.pos k - s.L * par s.L x.pos k)
  have h3 : 2 * |x.pos k - s.L * par s.L x.pos k| ≤ s.L - 1 := this
  have h4 : (0 : ℤ) < s.L := by exact_mod_cast s.odd.pos
  linarith

/-- 已揭示的胞腔的个数。 -/
theorem nn_bd (hρ : ρ + s.L ^ (s.J + 1) ≤ ρ') : nn b K (InR s.L z ρ) σ ≤ (s.L : ℝ) ^ 6 * (xR (St b K) σ z ρ' : ℝ) + nJ s ρ := by
  have h0 : nn b K (InR s.L z ρ) σ = ((((Ef (St b K) σ).filter fun c => InR s.L z ρ c.1).image Subtype.val).card : ℝ) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, nn, sE, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h0]
  refine near_bad_card _ (fun x hx => ?_) (fun x hx => ?_) hρ fun x hx _ => ?_
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hx; exact (s.mem_Cl.1 c.2).1
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx; exact (Finset.mem_filter.1 hc).2
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, h1, h2⟩ := fin_ex (S := St b K) rfl (Finset.mem_filter.1 hc).1
    refine ⟨par s.L a, h2, fun k => ?_⟩
    have h3 : 2 * |a k - s.L * par s.L a k| ≤ s.L - 1 := par_bound s.odd (a k)
    have h4 : |a k - c.1.pos k| ≤ s.r + 1 := h1 k
    have h5 := abs_sub_le (c.1.pos k) (a k) (s.L * par s.L a k)
    rw [abs_sub_comm (c.1.pos k) (a k)] at h5
    have h6 : (2 * s.r + 4 : ℤ) ≤ s.L := by exact_mod_cast (s.alg b).r_le
    linarith

/-! ### 坏块的个数 -/

lemma xR_mono (h : ρ ≤ ρ') : xR (St b K) σ z ρ ≤ xR (St b K) σ z ρ' := Finset.sum_le_sum fun j _ => Finset.card_le_card fun a ha => by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
  exact Finset.mem_filter.2 ⟨(mem_bxP s.odd.pos).2 (InR_mono (Q := ⟨j, a⟩) h ((mem_bxP s.odd.pos).1 h1)), h2⟩

/-- 最粗的场在区域中的部分。 -/
noncomputable def Bs (b : Sm) (z : Pos) (ρ : ℕ) : ℝ := ∑ P ∈ s.Cs.filter (InR s.L z ρ), s.bQ b P ^ 2

/-- `D` 的贡献。 -/
noncomputable def Dt (s : SD) : ℝ := if s.Ds = ∅ then 0 else 4 * 247 ^ 3 * (s.J : ℝ)

lemma SC_bd (h : ρ ≤ ρ') : SC (St b K) σ z ρ ≤ (s.L : ℝ) ^ 3 / s.ϱ ^ 2 * (sE b K (InR s.L z ρ') (m1f b) σ + sE b K (InR s.L z ρ') (f2 b) σ) := by
  have hϱ := s.ϱ1
  have hL := s.L0
  rw [sE, sE, ← Finset.sum_add_distrib, Finset.mul_sum, SC]
  refine (Finset.sum_le_sum fun c hc => (p_big c.1 (σ c) (Finset.mem_filter.1 hc).2.1).2).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => ?_
  · obtain ⟨h1, _, h3⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨h1, InR_mono h h3⟩
  · exact mul_nonneg (by positivity) (add_nonneg (m1f_nonneg c _) (f2_nonneg b c _))

lemma ST_bd (h : ρ ≤ ρ') : Alg.ST (s.sta b) z ρ ≤ (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ' := by
  have hϱ := s.ϱ1
  have hL := s.L0
  rw [Bs, Finset.mul_sum, Alg.ST]
  have h0 : ∀ P ∈ (s.sta b).Cs.filter (fun Q => 1 ≤ (s.sta b).pQ Q ∧ InR (s.alg b).L z ρ Q), ((s.alg b).L : ℝ) ^ (3 * (s.sta b).pQ P) ≤ (s.L : ℝ) ^ 3 * s.bQ b P ^ 2 := fun P hP => by
    obtain ⟨h1, h2⟩ := lp_big s.L1 (by linarith) (by norm_num : (0 : ℝ) < 5 / 3) (s.bQ b P) (Finset.mem_filter.1 hP).2.1
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h4 : 1 ≤ s.bQ b P / s.ϱ := (one_le_div (by linarith)).2 h1.le
    calc _ ≤ (s.bQ b P / s.ϱ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
      _ = (s.bQ b P / s.ϱ) ^ 2 := Real.rpow_two _
      _ ≤ s.bQ b P ^ 2 := pow_le_pow_left₀ (by linarith) (div_le_self (by linarith) hϱ) 2
  refine (Finset.sum_le_sum h0).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => by positivity)
  obtain ⟨h1, _, h3⟩ := Finset.mem_filter.1 hP
  exact Finset.mem_filter.2 ⟨h1, InR_mono h h3⟩

/-- **坏块的个数。** -/
theorem x_bd (hN : 1 ≤ s.N) (hAm : 2 * (CB s.L s.N * s.ϱ) ≤ s.Am) (hD : ∃ d₀, ∀ d ∈ s.Ds, d = d₀) (hout : ∀ k, 2 * (|z k| + ρ') ≤ s.ρ₀) (hρ : ρ + 125 * s.L ^ (s.J + 1) ≤ ρ') :
    (xR (St b K) σ z ρ : ℝ) ≤ 5 * 247 ^ 3 * (9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2) * (sE b K (InR s.L z ρ') (m1f b) σ + sE b K (InR s.L z ρ') (f2 b) σ) +
      16 * (s.L : ℝ) ^ 6 / s.Am ^ 4 * ee b K (InR s.L z ρ') σ + ((s.L : ℝ) ^ 3)⁻¹ * (xR (St b K) σ z ρ' : ℝ) + (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ') + Dt s := by
  obtain ⟨d₀, hd⟩ := hD
  have hL := s.L1
  have e1 : rp (s.alg b) ρ = ρ + 123 * s.L ^ (s.J + 1) := rfl
  have e2 : rq (s.alg b) (rp (s.alg b) ρ) = ρ + 123 * s.L ^ (s.J + 1) + 2 * s.L ^ (s.J + 1) := rfl
  have r1 : rp (s.alg b) ρ ≤ ρ' := by rw [e1]; omega
  have r2 : rq (s.alg b) (rp (s.alg b) ρ) ≤ ρ' := by rw [e2]; omega
  have h1 := count1 (T := s.sta b) (S := St b K) rfl σ z ρ (d₀ := d₀) (δ := 0) (fun d hd' k => by rw [hd d hd', sub_self, abs_zero]; exact le_rfl) fun k => by
    refine le_trans ?_ (hout k)
    have : ((rp (s.alg b) ρ : ℕ) : ℤ) ≤ ρ' := by exact_mod_cast r1
    linarith
  have h2 := (SD.ok K b).count2 (S := St b K) rfl (σ := σ) hN (fun a ha => Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 (by
      have h3 := ha k; have h4 := s.hM; have := abs_nonneg (a k)
      have h3' : 2 * |a k| ≤ s.ρ₀ := h3
      omega))) hAm (fun Q hQ => hQ.le) z (rp (s.alg b) ρ)
  have a1 := SC_bd (b := b) (K := K) (σ := σ) (z := z) r1
  have a2 := ST_bd (s := s) (b := b) (z := z) r1
  have hc : 0 ≤ (s.L : ℝ) ^ 3 / s.ϱ ^ 2 := by have := s.L0; positivity
  -- 不正则胞腔的个数
  have a3 : (((Ef (St b K) σ).filter fun c => 1 ≤ (s.alg b).p c.1 (σ c) ∧ InR (s.alg b).L z (rq (s.alg b) (rp (s.alg b) ρ)) c.1).card : ℝ) ≤
      (s.L : ℝ) ^ 3 / s.ϱ ^ 2 * (sE b K (InR s.L z ρ') (m1f b) σ + sE b K (InR s.L z ρ') (f2 b) σ) := by
    refine le_trans ?_ (SC_bd (b := b) (K := K) (σ := σ) (z := z) r2)
    rw [SC, ← nsmul_one]
    exact Finset.card_nsmul_le_sum _ _ _ fun c _ => one_le_pow₀ hL.le
  have a4 : ∑ Q ∈ (fin' (St b K) σ).filter (InR (s.alg b).L z (rq (s.alg b) (rp (s.alg b) ρ))), en (SD.cpt K b).D.Δ (s.alg b).L ((SD.cpt K b).Phi (St b K) σ) Q ≤ ee b K (InR s.L z ρ') σ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ).1, InR_mono r2 (Finset.mem_filter.1 hQ).2⟩) fun _ _ _ => en_nonneg _ _
  have a5 : (xR (St b K) σ z (rq (s.alg b) (rp (s.alg b) ρ)) : ℝ) ≤ xR (St b K) σ z ρ' := by exact_mod_cast xR_mono r2
  have hAm4 : 0 ≤ 16 * (s.L : ℝ) ^ 6 / s.Am ^ 4 := by have := s.L0; positivity
  have a6 := mul_le_mul_of_nonneg_left a4 hAm4
  have a7 := mul_le_mul_of_nonneg_left a5 (by have := s.L0; positivity : 0 ≤ ((s.L : ℝ) ^ 3)⁻¹)
  have h2' : ((ABs (St b K) σ z (rp (s.alg b) ρ)).card : ℝ) ≤ 16 * (s.L : ℝ) ^ 6 / s.Am ^ 4 * ee b K (InR s.L z ρ') σ + ((s.L : ℝ) ^ 3)⁻¹ * (xR (St b K) σ z ρ' : ℝ) +
      8 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2 * (sE b K (InR s.L z ρ') (m1f b) σ + sE b K (InR s.L z ρ') (f2 b) σ)) :=
    h2.trans (add_le_add (add_le_add a6 a7) (mul_le_mul_of_nonneg_left a3 (by norm_num)))
  have h3 : (if (s.sta b).D = ∅ then (0 : ℝ) else 4 * 247 ^ 3 * (((s.alg b).J : ℝ) + ((0 : ℕ) : ℝ) ^ 3)) = Dt s := by
    show (if s.Ds = ∅ then (0 : ℝ) else 4 * 247 ^ 3 * ((s.J : ℝ) + ((0 : ℕ) : ℝ) ^ 3)) = _
    unfold Dt; congr 2; norm_num
  rw [h3] at h1
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  linarith

end

end FC

end Flow

end ConformalPhi4
