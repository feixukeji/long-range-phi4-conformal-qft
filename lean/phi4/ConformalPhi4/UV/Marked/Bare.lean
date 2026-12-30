import ConformalPhi4.UV.Marked.Ratio

/-! 裸层上检验函数指数的六阶射流界。常数只用支集、上确界和 L¹ 界。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
variable {s : SD} (v : VB s) {r : ℕ} {f : E3 → ℝ} {M T : ℝ}

lemma source_cube (h : Tst f r) (hf : Continuous f) (hm : ∀ x, |f x| ≤ M) (φ : Sm) :
    ell f φ ≤ ∑ x ∈ Bxk r, (v.g₀/2 * en v.P.dφ s.L φ x + (M^2/(2*v.g₀)+v.g₀/2)) := by
  let F := fun y => |(φ:E3 → ℝ) y * f y|
  have hi : Integrable F := (h.mul_int φ).abs
  refine le_trans (b := ∑ x ∈ Bxk r, ∫ y in cb x, F y) ?_
    (sum_le_sum fun x hx => source_block v φ x (mem_Bxk.mp hx).1 hf hm)
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  have hg (x) (_ : x ∈ Bxk r) := hi.indicator (cb_meas x)
  simp_rw [← integral_indicator (cb_meas _)]
  rw [← integral_finsetSum _ hg]
  refine integral_mono hi (integrable_finsetSum _ hg) fun y => ?_
  have hn (x) (_ : x ∈ Bxk r) : 0 ≤ (cb x).indicator F y :=
    Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  by_cases hy : ‖y‖ ≤ r
  · obtain ⟨x,hx,hxy⟩ := Bxk_cov hy
    exact (Set.indicator_of_mem hxy F).symm.le.trans (single_le_sum hn hx)
  simp only [F,h.supp y (lt_of_not_ge hy),mul_zero,abs_zero]
  exact sum_nonneg hn

def price (r : ℕ) (M T : ℝ) := 2 * Real.exp (2*(v.P.h*T) +
  (Bxk r).card * ((M^2/(2*v.g₀)+v.g₀/2) + FSp.Cst v.A₀ v.g₀ v.P.h))

lemma price_pos (r : ℕ) (M T : ℝ) : 0 < price v r M T := by unfold price; positivity

lemma source_nice (h : Tst f r) :
    (fld v.P s.L s.odd).Nice (Bxk r) (ell f) := by
  refine ⟨fun _ _ => h.loc (s := s) v.P,h.meas,fun φ U => ?_⟩
  have he : (fun q : ℝ × ℝ => ((ell f (φ + U q) : ℝ) : ℂ)) =
      fun q => ((ell f φ + q.2 * ell f (U (0,1)) + q.1 * ell f (U (1,0)) : ℝ) : ℂ) := by
    funext q
    have hh : φ + U q = (φ + q.2 • U (0,1)) + q.1 • U (1,0) := by
      rw [← map_smul,← map_smul,add_assoc,← map_add]; congr 2; ext <;> simp
    rw [hh,h.line,h.line]
  rw [he]
  exact Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add (contDiff_snd.mul contDiff_const)).add (contDiff_fst.mul contDiff_const))

theorem source_bd (h : Tst f r) (hf : Continuous f) (hm : ∀ x, |f x| ≤ M)
    (ht : (∫ y, |f y|) ≤ T) :
    (fld v.P s.L s.odd).Bd (Bxk r)
      (fun φ => Real.exp (ell f φ) * ∏ x ∈ Bxk r, Real.exp (-v.B.V x φ)) (price v r M T) := by
  let E := fsp v.P s.L s.odd
  let S := Bxk r
  let V (x : Blk) := FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)
  refine ⟨(source_nice v h).exp.mul (Fld.Nice.prod _ (fun x hx =>
    (v.B.nice_V x).neg.exp.mono (singleton_subset_iff.mpr hx))),fun φ g hg => ?_⟩
  let G := fun z : ℂ => Complex.exp ((ell f φ:ℂ) + (ell f g:ℂ)*z -
    ∑ x ∈ S, E.locC x (V x) φ g z)
  have hd : Differentiable ℂ G :=
    (((differentiable_id.const_mul _).const_add _).sub
      (Differentiable.fun_sum fun x _ => FSp.locC_entire (A0_nonneg v)
        ((v.good x.lev).coef v.g0 x) φ g)).cexp
  have he (t : ℝ) : ((Real.exp (ell f (φ+t • g)) *
      ∏ x ∈ Bxk r, Real.exp (-v.B.V x (φ+t • g)) : ℝ) : ℂ) = G t := by
    rw [h.line,← Real.exp_sum,sum_neg_distrib,← Real.exp_add]
    simp only [G,S,V,FSp.locC_real,v.Veq,sub_eq_add_neg]
    push_cast
    rw [mul_comm (t:ℂ)]
  simp only [he]
  unfold price
  refine (JetN.Jn_entire hd (by positivity) ?_ _).trans
    (le_mul_of_one_le_right (price_pos v r M T).le ?_)
  swap
  · simpa using (fld v.P s.L s.odd).prod_G_mono (empty_subset (Bxk r)) φ
  intro z hz
  simp only [G,Complex.norm_exp,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.re_sum]
  apply Real.exp_le_exp.mpr
  have hb : ((ell f g:ℂ)*z).re ≤ 2*(v.P.h*T) := by
    refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul hz ((h.le (s := s) v.P hg).trans
      (mul_le_mul_of_nonneg_left ht (hpos _).le)) (abs_nonneg _) (by norm_num)
  rw [← nsmul_eq_mul,← sum_const]
  have hs := source_cube v h hf hm φ
  have hu : ell f φ - ∑ x ∈ S, (E.locC x (V x) φ g z).re ≤
      ∑ _x ∈ Bxk r, (M^2/(2*v.g₀)+v.g₀/2 + FSp.Cst v.A₀ v.g₀ v.P.h) := by
    refine (sub_le_sub hs (le_refl _)).trans ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x hx => ?_
    have ha := FSp.stab (E := E) v.g0 (v.good x.lev).lo (v.good x.lev).hi
      (v.good x.lev).c2 (v.good x.lev).c0 (φ := φ) (hg x hx) hz
    rw [mul_assoc (v.g₀/2),← FSp.quart_eq] at ha
    rw [← cb_en (P := v.P) s.odd]
    change _ - (E.locC x (V x) φ g z).re ≤ _
    change v.g₀/2 * _ - FSp.Cst v.A₀ v.g₀ v.P.h ≤ (E.locC x (V x) φ g z).re at ha
    linarith only [ha]
  linarith only [hb,hu]

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}

def bareLimit (H : Ready W w e) (O : Orbit P e) (n : ℕ) (p : Test) :=
  limUnder atTop (fun j => value H O n j p)

def errorCost (H : Ready W w e) (O : Orbit P e) (r : ℕ) (M T : ℝ) :=
  Bulk.C157 w.Cp (1/2) w.M₁ (price (H.volumeData O) r M T) (Bxk r)

theorem bare_tail (H : Ready W w e) (O : Orbit P e) (n : ℕ) {p : Test}
    (hp : HasCompactSupport p) (he : fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ p = f)
    (h : Tst f r) (hm : ∀ x, |f x| ≤ M) (ht : (∫ y, |f y|) ≤ T) :
    |bareLimit H O n p| ≤ errorCost H O r M T ∧
    ∀ᶠ j in atTop,
      |value H O n j p - bareLimit H O n p| ≤ errorCost H O r M T * (1/2)^j := by
  let v := H.volumeData O
  let I := H.insertion O
  have hf : Continuous f := he ▸ fU_cont ..
  obtain ⟨z,hz,hz'⟩ := Bulk.lemma_15_7 v.fl v.est I.estT v.R2 v.sm I.si v.se
    (price_pos v r M T) (Bxk_conn P.L r) (source_bd v h hf hm ht)
  have hb : ∀ᶠ j in atTop, |value H O n j p - z| ≤ errorCost H O r M T * (1/2)^j := by
    filter_upwards [boxes_cover P.odd P.L180 r,eventually_ge_atTop 1,value_eq H O n hp]
      with j hj hj' hv
    rw [hv,sourceRatio]
    simp only [observe,he]
    exact (hz' _ v.B.V
      ⟨boxes_levels P.odd P.L180 j,v.B.nice_V,fun _ _ => rfl,hj⟩ j j hj' le_rfl
      ⟨⟨0,0⟩,mem_Bxk.mpr ⟨rfl,by simp⟩,boxes_active P.odd P.L180 j⟩ 0 (O.reg_zero W _)).2
  have hh : Tendsto (fun j => value H O n j p) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using
      (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hb
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (errorCost H O r M T)))
  rw [bareLimit,hh.limUnder_eq]
  exact ⟨hz,hb⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
