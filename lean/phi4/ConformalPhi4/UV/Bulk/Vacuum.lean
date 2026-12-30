import ConformalPhi4.UV.Bulk.Single

/-! 真空归一化。按子块重排 R 项，用平移不变性化到中心小聚合物。
协方差的四次幂只在整个空间积分一次。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {l : Blk}

lemma section_sum {K₁ : ℝ} {L : ℕ} (D : CovarianceData K₁ 6 L ε) (hL : 0 < L)
    (l : Blk) (p : ℕ) :
    (∑ W ∈ Flow.sm L l, ∫ x in cb l, covarianceSection L (scalingDimension ε) D.cov p W x) =
      ∫ y, covariancePower L (scalingDimension ε) D.cov p y := by
  let c := ∫ y, ‖covariancePower L (scalingDimension ε) D.cov p y‖
  have hi (W : Finset Blk) : IntegrableOn (covarianceSection L (scalingDimension ε) D.cov p W)
      (cb l) := by
    refine (integrableOn_const (C := c) (s := cb l) (μ := volume) (by simp [cb_vol])).mono'
      (covarianceSection_measurable D p W).aestronglyMeasurable
      (Eventually.of_forall fun x => covarianceSection_bound D hL p W x)
  rw [← integral_finsetSum _ (fun W _ => hi W)]
  refine (setIntegral_congr_fun (cb_meas l) (fun x hx => sum_covarianceSection D hL p hx)).trans ?_
  simp [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,cb_vol]

abbrev powInt (O : Orbit P ε) (J : O.S.rg.Shell) (p : ℕ) :=
  ∫ y, covariancePower P.L (scalingDimension ε) J.D.cov p y

lemma pow_close (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) (p : ℕ) :
    Close (fun k => powInt O (O.J k) p) (fun _ => powInt O J p) := by
  have ht : Tendsto (fun k => powInt O (O.J k) p - powInt O J p) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (decay O (8 * vpCost P.L (scalingDimension ε) (N.U*(1+N.W)) p))
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Real.norm_eq_abs]
    exact power_integral (hj.covariance hg hk.ne') p
  have hn : Tendsto (fun k => powInt O (O.J k) p) atTop (𝓝 (powInt O J p)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by
      simpa only [dist_eq_norm] using tendsto_zero_iff_norm_tendsto_zero.mp ht)
  refine ⟨⟨_,hn.isCompact_insert_range,?_⟩,?_⟩
  · exact fun k => ⟨Set.mem_insert_of_mem _ (Set.mem_range_self k),Set.mem_insert ..⟩
  simpa only [dist_eq_norm] using tendsto_zero_iff_norm_tendsto_zero.mp ht

def scalarVac (O : Orbit P ε) (J : O.S.rg.Shell) (k m : ℕ) :=
  Complex.exp (-(12 * ((((P.L:ℝ)^ε:ℝ):ℂ) * (O.x k).g)^2 * (powInt O J 4:ℂ) +
    (m:ℂ) * wickConstant (ctAt P.L ε J.D.cov) (total O J k)))

lemma vac_eq (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (hl : l.lev = 1) :
    vac O I k l = scalarVac O I k (kids P.L {l}).card := by
  let c := ctAt P.L ε I.D.cov
  let a := coef O I k
  have hr (x : Blk) (hx : x ∈ kids P.L {l}) :
      (∑ X ∈ Flow.sm P.L x, wickConstant c (a X)) = wickConstant c (total O I k) := by
    have hv := kids_level P.odd (i := 0) (Z := {l}) (by simpa using hl) x hx
    have he (i) : (∑ X ∈ Flow.sm P.L x, a X i) = total O I k i :=
      sum_stepRCoef_shift I.M _ P.odd.pos (O.adm k).symmetry (O.adm k).regular hv i
    simp only [wickConstant,sum_add_distrib,← mul_sum,he]
  have h := sum_closed_extraction P.odd hl (fun X _ => wickConstant c (a X))
  rw [sum_congr rfl hr,sum_const,nsmul_eq_mul] at h
  unfold vac scalarVac stepF₀ extractF₀
  rw [sum_add_distrib,← mul_sum,← Complex.ofReal_sum]
  erw [section_sum I.D P.odd.pos l 4,h]
  rfl

lemma total_five (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Close (fun k => total O (O.J k) k 5) (fun k => total O J k 5) := by
  apply Close.sum (Flow.sm P.L FSp.Δ₀) (f := fun X k => coef O (O.J k) k X 5)
    (g := fun X k => coef O J k X 5)
  intro X hx
  have hp := ((mem_sm_iff P.odd.pos).mp hx).1
  have hf := (g_close O).pair ((m_close O).pair ((cp_close hj hg).pair
    (jet_close h hj hg hp (j := 0) (by decide))))
  exact hf.map (f := fun z => Complex.exp ((X.card:ℂ) *
    (3*z.1*((((P.L:ℝ)^(-(3-ε)/2) * z.2.2.1):ℝ):ℂ)^2 -
      z.2.1*((((P.L:ℝ)^(-(3-ε)/2) * z.2.2.1):ℝ):ℂ))) / X.card * z.2.2.2) (by fun_prop)

lemma scalar_close (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (m : ℕ) :
    Close (fun k => scalarVac O (O.J k) k m) (fun k => scalarVac O J k m) := by
  have h₀ := total_close h hj hg (i := 0) (.inl rfl)
  have h₁ := total_close h hj hg (i := 1) (.inr rfl)
  have ht := (ct_close hj hg).pair ((total_five h hj hg).pair (h₁.pair h₀))
  have hw := ht.map (f := fun z => z.2.1 + (z.1:ℂ)*z.2.2.1 + 3*(z.1:ℂ)^2*z.2.2.2) (by fun_prop)
  have hc := (g_close O).pair ((pow_close hj hg 4).pair hw)
  have hres := hc.map (f := fun z => Complex.exp (-(12 * ((((P.L:ℝ)^ε:ℝ):ℂ) * z.1)^2 *
    (z.2.1:ℂ) + (m:ℂ)*z.2.2))) (by fun_prop)
  simp only [scalarVac,wickConstant,ctAt,Orbit.ct] at hres ⊢
  exact hres

lemma vac_le (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (hl : l.lev = 1) :
    ‖vac O I k l‖ ≤ 2 := by
  have hb := ((I.H.extractionStability _ _ (by norm_num) (by norm_num) (O.adm k)).2.2.1 l hl).1
  rw [vac,Complex.norm_exp,← Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (by rw [norm_neg]; exact hb)

theorem vacuum (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    VacuumComparison O J := by
  refine ⟨2,zero_le_two,fun d hd => ?_⟩
  have hh := (eventually_all_finset (range (fineSize P.L 1 + 1))).mpr fun m _ =>
    (tendsto_zero_iff_norm_tendsto_zero.mp (scalar_close h hj hg m).diff).eventually_le_const
      (mul_pos two_pos hd)
  filter_upwards [hh] with k hk l hl
  refine ⟨vac_le O _ _ hl,vac_le O _ _ hl,?_⟩
  rw [vac_eq O _ _ hl,vac_eq O _ _ hl]
  exact hk _ (mem_range.mpr (Nat.lt_succ_of_le (kids_count (card_singleton l).le)))

end
end ConformalPhi4.Flow.FC.UV.Bulk
