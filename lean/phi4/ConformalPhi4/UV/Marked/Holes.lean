import ConformalPhi4.UV.Marked.Buffer

/-! 混合铺砌的挖洞。保留 (4/5)^d 即可适配 SmallEnd 给出的权。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset GasLog Classical Polymer
attribute [local irreducible] Dg
variable {T : Blk → Blk → Prop} {Λ X : Finset Blk} {D d : ℕ}
    {a z : Finset Blk → ℝ} {θ b : ℝ}

lemma bridge_decay (h : HypR T Λ D (fun Y _ => (a Y : ℂ)) z θ b)
    (ha : ∀ Y, ¬ Conn T Y → a Y = 0)
    (hp : 0 ≤ θ) (hb : 16 * D ≤ b)
    (A B : Finset Blk) (hd : ∀ Y ∈ bridges T Λ A B, d ≤ Y.card) :
    |crossLog T Λ a A B| ≤ (4/5:ℝ)^d * (6*θ) * (A.card * (5/b*Real.exp 1)) := by
  have h0 : 0 < b := zero_lt_one.trans h.ρ_gt
  have hD : D * (5/b * Real.exp 1) ≤ 1 := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_one h0]
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  let S := bridges T Λ A B
  have hs : S ⊆ Λ.powerset.filter (Conn T) := filter_subset _ _
  have hsum : ∑ Y ∈ S, (5/b)^Y.card ≤ A.card * (5/b*Real.exp 1) := by
    refine (sum_meet_le S A (fun Y => (5/b)^Y.card) (fun _ => by positivity)
      (fun Y hY => (mem_filter.mp hY).2.1)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x _ => ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
      (fun _ _ _ => by positivity)).trans (sum_conn_le h.symm h.deg (by positivity) hD x)
  have hh := (Jet.norm_le_J _ _).trans (crossLog_jet (a := fun Y _ => a Y)
    h (fun Y hn _ => ha Y hn) A B).2
  simp only [Complex.norm_real,Real.norm_eq_abs] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun Y hy => ?_
  have h₁ : (Y.card:ℝ) ≤ 2^Y.card := by exact_mod_cast Y.card.lt_two_pow_self.le
  have h₂ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) (hd Y hy)
  calc
    _ ≤ 6*θ*2^Y.card * (2/b)^Y.card := by gcongr
    _ = (4/5:ℝ)^Y.card * (6*θ) * (5/b)^Y.card := by
      rw [mul_right_comm,show (4/5:ℝ)^Y.card * (6*θ) * (5/b)^Y.card =
        6*θ*((4/5:ℝ)*(5/b))^Y.card by rw [mul_pow]; ring,
        show (4/5:ℝ)*(5/b) = 2/b*2 by ring,mul_pow]
      ring
    _ ≤ _ := by gcongr

lemma spread_exp {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x ≤ M) (hv : y ≤ M) :
    |x-y| ≤ |Real.log x - Real.log y| * M := by
  have hh (u v : ℝ) (h : 0 < u) (k : 0 < v) (hn : u ≤ M) :
      u-v ≤ |Real.log u - Real.log v| * M := by
    have he := Real.add_one_le_exp (Real.log v-Real.log u)
    rw [Real.exp_sub,Real.exp_log h,Real.exp_log k,le_div_iff₀ h] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) h.le |>.trans
      (mul_le_mul_of_nonneg_left hn (abs_nonneg _)))
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hh x y hx hy hu,by rw [abs_sub_comm (Real.log x)]; exact hh y x hy hx hv⟩

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {n j r s : ℕ}

abbrev tiles (L j n : ℕ) := tl L (boxes L j) n
def weights (O : Orbit P e) (n j : ℕ) (X : Finset Blk) :=
  O.bulk.Kv (boxes P.L j) O.bulk.V n X 0
def pot (O : Orbit P e) (x : Blk) := O.bulk.V x 0
def holeAt (O : Orbit P e) (n j : ℕ) (Λ X : Finset Blk) :=
  Volume.endRatio (Tch P.L) Λ (pot O) (weights O n j) X

def holeMax (L m : ℕ) : ℝ := (2^(2*Dg L) * 2 : ℝ)^m

lemma mixed_hyp (H : Ready W w e) (O : Orbit P e) (hΛ : Λ ⊆ tiles P.L j n) :
    HypR (Tch P.L) Λ (2*Dg P.L)
      (fun Y _ => (Volume.activity (pot O) (weights O n j) Y : ℂ))
      (fun Y => costs (H.volumeData O) (boxes P.L j) n Y * W.C₁ ^ Y.card)
      (e^(1/8:ℝ)) w.ratio := by
  have hf : ∀ x ∈ Λ, O.fldO.p x 0 ≤ 1 := fun _ _ => by rw [map_zero]; exact zero_le_one
  have hh := Bulk.hypR O.isFlow (O.est H.unit) H.rad (boxes_levels P.odd P.L180 j)
    H.tree H.terminal O.bulk.nice_V hΛ (O.reg_zero W Λ) hf
  simp only [smul_zero,add_zero,Bulk.zz,Bulk.Vv,ite_self] at hh
  exact hh

lemma hole_form (H : Ready W w e) (O : Orbit P e) (hΛ : Λ ⊆ tiles P.L j n) (hx : X ⊆ Λ) :
    0 < holeAt O n j Λ X ∧
    Real.log (holeAt O n j Λ X) = (∑ x ∈ X, pot O x) -
      holeLog (Tch P.L) Λ (Volume.activity (pot O) (weights O n j)) (nbr (Tch P.L) Λ X) ∧
    holeAt O n j Λ X ≤ holeMax P.L X.card := by
  have h := mixed_hyp H O hΛ
  let T := Tch P.L
  let a := Volume.activity (pot O) (weights O n j)
  have hp (S) (hs : S ⊆ Λ) : 0 < Xi T a S := Xi_pos (a := fun Y _ => a Y) h S hs
  obtain ⟨_,hn,he⟩ := Volume.ratio_formula h.refl hp hx
  refine ⟨hn,he,?_⟩
  have hN : nbr T Λ X ⊆ Λ := filter_subset _ _
  have h₁ := ratio_real (a := a) h hN
  have h₂ := Real.log_le_log (hp _ sdiff_subset) h₁
  rw [Real.log_mul (by positivity) (hp _ subset_rfl).ne',Real.log_pow] at h₂
  have h₃ : ∑ x ∈ X, pot O x ≤ X.card * Real.log 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => (le_abs_self _).trans ((O.V_zero x).trans H.vacuum)
  have h₄ : ((nbr T Λ X).card:ℝ) ≤ (2 * Dg P.L:ℝ)*X.card := by
    exact_mod_cast card_nbr h.deg hx
  rw [holeAt,holeMax,← Real.log_le_log_iff hn (by positivity),he,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  change (∑ x ∈ X, pot O x) - (Real.log (Xi T a Λ) - Real.log (Xi T a (Λ \ nbr T Λ X))) ≤ _
  push_cast
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ (Real.log_pos one_lt_two).le]

lemma mixed_bound (H : Ready W w e) (O : Orbit P e) {X : Finset Blk}
    (hX : X ⊆ anchor n r) (hb : anchor n s ⊆ act (boxes P.L j) n)
    (hs : r+2*d+1 ≤ s) :
    let W₀ := anchor n s
    let Λ := tiles P.L j n
    |holeAt O n j Λ X - holeAt O n j W₀ X| ≤ (4/5:ℝ)^d *
      ((6*e^(1/8:ℝ)) * ((2*Dg P.L*X.card:ℝ) * (5/w.ratio*Real.exp 1)) * holeMax P.L X.card) := by
  intro W₀ Λ
  have hW : W₀ ⊆ Λ := fun _ hx => mem_tl.mpr (Or.inr (hb hx))
  have hx : X ⊆ W₀ := hX.trans (anchor_mono (by omega))
  obtain ⟨hp,hf,hu⟩ := hole_form H O (show Λ ⊆ tiles P.L j n from subset_rfl) (hx.trans hW)
  obtain ⟨hp',hf',hu'⟩ := hole_form H O hW hx
  refine (spread_exp hp hp' hu hu').trans ?_
  rw [hf,hf',sub_sub_sub_cancel_left,abs_sub_comm,Volume.boundary_log hW]
  have hh := mixed_hyp H O (show Λ ⊆ tiles P.L j n from subset_rfl)
  have hn (Y) (hy : ¬ Conn (Tch P.L) Y) : Volume.activity (pot O) (weights O n j) Y = 0 := by
    rw [Volume.activity,weights,Bulk.Kv_conn (boxes_levels P.odd P.L180 j) n _ hy]
    exact zero_mul _
  have hβ := H.terminal.β_nonneg
  have hρ : 16 * ((2*Dg P.L:ℕ):ℝ) ≤ w.ratio := by push_cast; linarith [H.terminal.ρ_ge]
  have hc := bridge_decay hh hn hβ hρ (nbr (Tch P.L) Λ X) (Λ \ W₀) (fun _ => buffer (boxes_levels P.odd P.L180 j) hb hX hs)
  have ht : ((nbr (Tch P.L) Λ X).card:ℝ) ≤ 2 * Dg P.L * X.card := by
    exact_mod_cast card_nbr hh.deg (hx.trans hW)
  have hv : 0 < w.ratio := zero_lt_one.trans H.terminal.ρ1
  have hm : 0 ≤ holeMax P.L X.card := by unfold holeMax; positivity
  refine (mul_le_mul_of_nonneg_right hc hm).trans ?_
  have hp₀ : 0 ≤ (4/5:ℝ)^d * (6*e^(1/8:ℝ)) := by positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 5/w.ratio*Real.exp 1)) hp₀) hm).trans_eq (by ring)

end
end ConformalPhi4.Flow.FC.UV.Marked
