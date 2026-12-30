import ConformalPhi4.UV.Marked.Short

/-! 对每个固定检验，去掉观察层后第 m 层以上的全部噪声。
m 的门限先于 n 和 j。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Abstract (scale scale_apply)
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {n j : ℕ} {D : DCutoff} {J : O.S.rg.Shell} {f : Test} {δ : ℝ}

def shortValue (H : Ready W w e) (O : Orbit P e) (n m j : ℕ) (f : Test) :=
  prefixValue H O n j (n+m) (n+m) f

theorem unit_window (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hh : Fluct O) (hf : InBall 1 f) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ 1, ∀ j, n+m ≤ j →
      |prefixValue H O n j j j f - shortValue H O n m j f| ≤ δ := by
  obtain ⟨B,hB,h⟩ := source_tail H hj hg hh hf
  have ht (C : ℝ) : ∀ᶠ k : ℕ in atTop, (1/2:ℝ)^k*C ≤ δ/3 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const C).eventually_le_const (by rw [zero_mul]; positivity)
  obtain ⟨d,hd⟩ := (ht B).exists
  obtain ⟨C,hC⟩ := fixed_tail H hj hg hh hf d
  filter_upwards [eventually_gt_atTop d,(tendsto_sub_atTop_nat d).eventually (ht C)]
    with m hm hk n hn j hj'
  have h₁ := (h n hn j j d (by omega) le_rfl).trans hd
  have h₂ := (hC n hn j (m-d) (by omega) (by omega)).trans hk
  rw [show n+d+(m-d)=n+m by omega] at h₂
  have h₃ := (h n hn j (n+m) d (by omega) hj').trans hd
  rw [abs_sub_comm] at h₃
  unfold shortValue
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ ((abs_sub_le _ _ _).trans
    (add_le_add h₂ h₃))).trans ?_)
  linarith

lemma scale_to_unit (P : Plan N) (e : ℝ) (hf : HasCompactSupport f) :
    ∃ k : ℕ, ∃ g, InBall 1 g ∧ ∀ n, source P.L (scalingDimension e) n f =
      source P.L (scalingDimension e) (n+k) g := by
  obtain ⟨R,hR⟩ := inBall_of_compact hf
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt P.L1).eventually_ge_atTop R).exists
  have hp := pow_pos (zero_lt_one.trans P.L1) k
  let t := Real.log ((P.L:ℝ)^k)⁻¹
  have he : Real.exp t = ((P.L:ℝ)^k)⁻¹ := Real.exp_log (inv_pos.mpr hp)
  refine ⟨k,scale (scalingDimension e) t f,fun x hx => ?_,fun n => ?_⟩
  · rw [scale_apply,he,inv_inv,hR _ ?_,mul_zero]
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact hk.trans_lt (lt_mul_of_one_lt_right hp hx)
  apply Subtype.ext
  rw [source_eq,source_eq,fU_scale (inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) _)),he,
    pow_add,mul_inv,mul_div_cancel_right₀ _ (inv_ne_zero hp.ne')]

lemma prefix_congr (H : Ready W w e) (O : Orbit P e) {k : ℕ} {g : Test}
    (h : source P.L (scalingDimension e) n f = source P.L (scalingDimension e) k g)
    (j l i : ℕ) : prefixValue H O n j l i f = prefixValue H O k j l i g := by
  simp only [prefixValue,insertionShift,h]

theorem window (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hh : Fluct O) (hf : HasCompactSupport f) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ 1, ∀ j, n+m ≤ j →
      |prefixValue H O n j j j f - shortValue H O n m j f| ≤ δ := by
  obtain ⟨k,g,hu,he⟩ := scale_to_unit P e hf
  filter_upwards [eventually_ge_atTop k,(tendsto_sub_atTop_nat k).eventually
    (unit_window H hj hg hh hu hδ)] with m hm ht n hn j hj'
  unfold shortValue
  rw [prefix_congr H O (he n),prefix_congr H O (he n)]
  have hw := ht (n+k) (by omega) j (by omega)
  simpa only [shortValue,show n+k+(m-k)=n+m by omega] using hw

theorem window_value (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hh : Fluct O) (hf : HasCompactSupport f) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ 1, ∀ᶠ j in atTop,
      |value H O n j f - shortValue H O n m j f| ≤ δ := by
  filter_upwards [window H hj hg hh hf hδ] with m hm n hn
  filter_upwards [prefix_full H O n hf,eventually_ge_atTop (n+m)] with j hj h
  rw [hj]; exact hm n hn j h

end
end ConformalPhi4.Flow.FC.UV.Marked
