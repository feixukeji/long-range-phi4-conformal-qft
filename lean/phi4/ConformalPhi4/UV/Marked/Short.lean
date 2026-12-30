import ConformalPhi4.UV.Marked.Truncate

/-! 先停止外源，若干层后停止体积分。两个停止位置都可在
选取放大层之前固定。盒的空间大小始终不变。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
attribute [local irreducible] Dg
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {n i j r l d : ℕ} {D : DCutoff} {J : O.S.rg.Shell} {f : Test}
  {M t : ℝ} {u : Sm}

lemma fixed_jet (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hf : HasCompactSupport f) (d : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ n, ∀ a ∈ mi 6, ∀ x,
      |(pa a (physicalShift H O n (n+d) f) : E3 → ℝ) x| ≤ B := by
  obtain ⟨C,hC,hc⟩ := bands_integral hj hg
  obtain ⟨_,M,hM⟩ := boundedTest_of_compact hf
  have hd : 1 ≤ 2*scalingDimension e := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.1]
  have hu : 2*scalingDimension e ≤ 3/2 := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.2]
  have hl := inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) d)
  have hp := hM.2.1
  have := D.massD_nonneg []
  refine ⟨C*M+D.massD []*(((P.L:ℝ)^d)⁻¹)^(2*scalingDimension e-3)*M,by positivity,
    fun n a ha x => ?_⟩
  have hb := hM.2.2 a ha
  simp_rw [pa_wd] at hb
  have ht := shift_bound H (fun k => (hc k).2) hf n d (wd a) hp hb x
  rw [map_sub] at ht
  have hq := mul_le_of_le_one_left hC (Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_pow₀ P.L1.le (n := n)) (show 2*scalingDimension e-3 ≤ 0 by linarith))
  rw [pa_wd]
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans
    (ht.trans (mul_le_mul_of_nonneg_right hq hp)))).trans (add_le_add le_rfl ?_)
  exact smear_bound D hd hl ((inv_le_one_of_one_le₀ (one_le_pow₀ P.L1.le)).trans
    (one_le_pow₀ P.L1.le (n := n))) hu _ hp hb x

lemma fixed_supported (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hf : InBall 1 f) (d : ℕ) :
    ∃ B, ∀ n, Supported O (n+d) 2 (insertionShift H O n (n+d) f) B := by
  obtain ⟨C,hC,hc⟩ := fixed_jet H hj hg hf.compact d
  let q := (P.L:ℝ)^d
  have hp : 1 ≤ q := one_le_pow₀ P.L1.le
  have he (n : ℕ) : O.scale (n+d) (insertionShift H O n (n+d) f) =
      scl (amp P e d) q (physicalShift H O n (n+d) f) := by
    ext x
    rw [scale_eval,amp_add,pow_add,scl_apply,physicalShift,scl_apply,smul_smul]
    unfold q amp
    ring
  refine ⟨amp P e d * q^6 * C,fun n => ⟨fun x hx => ?_,fun a ha x => ?_⟩⟩
  · rw [he,scl_apply,shift_formula H O n d hf.compact,cvl_apply (physical_cs H O n d)]
    apply mul_eq_zero_of_right
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    by_cases hz : q ≤ ‖z‖
    · exact mul_eq_zero_of_left (physical_support H O n d hz) _
    have hh : 1 < ‖q • x - z‖ := by
      have := norm_sub_norm_le (q • x) z
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hp)] at this
      push_cast at hx; nlinarith
    exact mul_eq_zero_of_right _ (hf (euclid _) (hh.trans_le (toLp_ge _)))
  rw [he,pa_scl,scl_apply,abs_mul,abs_of_nonneg (mul_nonneg (amp_pos ..).le
    (pow_nonneg (zero_le_one.trans hp) _))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (mem_mi.mp ha))
    (amp_pos ..).le) (hc n a ha _) (abs_nonneg _) (mul_nonneg (amp_pos ..).le
      (pow_nonneg (zero_le_one.trans hp) _))

lemma prefix_gas_eq (H : Ready W w e) (O : Orbit P e) (n j l i : ℕ) (f : Test) :
    let Z := O.bulk.ZZ (boxes P.L j) O.bulk.V l
    prefixValue H O n j l i f =
      gain (source P.L (scalingDimension e) n f) (insertionShift H O n i f) 1 *
        (Z (insertionShift H O n i f) / Z 0) := by
  let v := H.volumeData O
  have hz := Bulk.Zi_eq v.fl v.est v.sm.s156.κ_nonneg v.sm.s156.p_nonneg v.R2
    (boxes_levels P.odd P.L180 j) v.B.nice_V (fun _ _ => rfl) l
  rw [prefixValue,total,denom,one_smul,add_zero]
  erw [hz,hz,mul_div_assoc,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

lemma fixed_tail (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hh : Fluct O) (hf : InBall 1 f) (d : ℕ) :
    ∃ C, ∀ n ≥ 1, ∀ j k : ℕ, n+d < j → n+d+k ≤ j →
      |prefixValue H O n j j (n+d) f - prefixValue H O n j (n+d+k) (n+d) f| ≤ (1/2)^k*C := by
  obtain ⟨B,hB⟩ := fixed_supported H hj hg hf d
  let G := Real.exp (4*Volume.mass (f ∘ euclid)*B/2)
  let b := zCost H O 2 B
  refine ⟨G*((2^17+1)*b),fun n hn j k ht hk => ?_⟩
  let y := insertionShift H O n (n+d) f
  have ha := two_active P ht
  obtain ⟨c,hc,hz⟩ := (hB n).tail H hh (by omega) ha k hk
  have h := boxes_levels P.odd P.L180 j
  obtain ⟨h₀,_⟩ := active_origin P.odd P.L180 j
  have he := hc.at_end (hh.control H) h h₀ (by omega)
  rw [add_zero,zz_double,zz_double] at he
  have hu : Supported O (n+d) 2 ((1:ℝ) • y) B := by rw [one_smul]; exact hB n
  have hw : 1 * amp P e n ≤ 4 * amp P e (n+d) := by
    rw [one_mul,amp_add]
    have hi : 1 ≤ amp P e d := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (amp_ge O d)
    nlinarith only [amp_pos P e n,mul_le_mul_of_nonneg_left hi (amp_pos P e n).le]
  have hG := hu.gain_bound hf.compact zero_le_one hw
  rw [prefix_gas_eq,prefix_gas_eq,← mul_sub,abs_mul,abs_of_pos (show 0 < gain (source P.L (scalingDimension e) n f) (insertionShift H O n (n+d) f) 1 from Real.exp_pos _)]
  rw [abs_sub_comm _ c] at he
  refine (mul_le_mul hG ((abs_sub_le _ c _).trans (add_le_add hz he)) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  unfold G b
  ring

end
end ConformalPhi4.Flow.FC.UV.Marked
