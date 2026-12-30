import ConformalPhi4.Limit.Bulk

/-! 先固定外场，再用 C² 方向上的一阶界把 H_N 换成固定 H_d。
这一逼近不要求活动度空间完备。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {X B : Finset Blk}
  {f : Test} {r : ℕ} {σ : ℕ} {hσ : 2 ≤ σ}

lemma Converges.approx {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    {F : Index A → Y} (h : ∀ δ > (0:ℝ), ∃ G, Converges A G ∧
      ∀ᶠ i in uv A, ‖F i - G i‖ ≤ δ) : Converges A F := by
  unfold Converges
  apply cauchy_map_iff_exists_tendsto.mp
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance,Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  have hp : 0 < δ/4 := by positivity
  obtain ⟨G,⟨z,hz⟩,he⟩ := h (δ/4) hp
  have hh := he.and (Metric.tendsto_nhds.mp hz (δ/4) hp)
  have h' : ∀ᶠ i in uv A, dist (F i) z < δ/2 := by
    filter_upwards [hh] with i hi
    refine (dist_triangle (F i) (G i) z).trans_lt ?_
    rw [dist_eq_norm (F i)]
    linarith [hi.1,hi.2]
  filter_upwards [tendsto_fst.eventually h',tendsto_snd.eventually h'] with p h₁ h₂
  rw [dist_zero_right,← dist_eq_norm]
  exact (dist_triangle_right _ _ z).trans_lt (by linarith [h₁,h₂])

lemma reg_segment {κ B : ℝ} (hk : 0 ≤ κ) {x y : BMS.Field σ hσ X}
    (hx : largeReg κ x ≤ B) (hy : largeReg κ y ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : largeReg κ (x+t • (y-x)) ≤ B := by
  have he : x+t • (y-x) = (1-t) • x + t • y := by rw [smul_sub,sub_smul,one_smul]; abel
  rw [he]
  have h := gradient_convex.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  have H : gradientEnergy ((1-t) • x + t • y) ≤ max (gradientEnergy x) (gradientEnergy y) := by
    rcases le_total (gradientEnergy x) (gradientEnergy y) with h'|h'
    · rw [max_eq_right h']; nlinarith [ht.2]
    · rw [max_eq_left h']; nlinarith [ht.1]
  rcases le_max_iff.mp H with h|h
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hk)).trans hx
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hk)).trans hy

lemma jet_lipschitz {F : BMS.Field σ hσ X → ℂ} (hr : Regular F)
    {h κ B G t : ℝ} (hh : 0 < h) (hk : 0 ≤ κ) (hb : 0 ≤ B)
    (hn : fieldNorm h κ F ≤ ENNReal.ofReal B)
    {x y : BMS.Field σ hσ X} (hx : largeReg κ x ≤ G) (hy : largeReg κ y ≤ G)
    (ht : 0 < t) (hd : directionNorm σ hσ X (y-x) ≤ t) :
    ‖F y - F x‖ ≤ t * (h⁻¹ * (B*G)) := by
  let u := y-x
  let p := directionNorm σ hσ X
  have hG : 0 ≤ G := (Real.exp_pos _).le.trans hx
  have hs : ContDiff ℝ 9 F := hr.fixed.smooth 0
  have hi (a : ℝ) : HasDerivAt (fun b : ℝ => F (x + b • u))
      (fderiv ℝ F (x+a • u) u) a := by
    have h : HasDerivAt (fun b : ℝ => x + b • u) u a := by
      simpa using ((hasDerivAt_id' a).smul_const u).const_add x
    exact ((hs.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ h)
  suffices ‖F (x+(1:ℝ) • u) - F (x+(0:ℝ) • u)‖ ≤ t * (h⁻¹ * (B*G)) by
    simpa [u] using this
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun a : ℝ => F (x+a • u))
    (fun a _ => (hi a).hasDerivWithinAt) (fun a ha => ?_)
  let z := x + a • u
  have hj : fieldJet h F z ≤ ENNReal.ofReal (B*G) := by
    rw [ENNReal.ofReal_mul hb]
    exact (fieldJet_le_fieldNorm_mul _ _ _ _).trans (mul_le_mul hn (ENNReal.ofReal_le_ofReal
      (reg_segment hk hx hy ⟨ha.1,ha.2.le⟩)) zero_le zero_le)
  have ht' : p (t⁻¹ • u) ≤ 1 := by
    rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,mul_one]
    exact hd
  have hh' := (sharp_eval_le (p := p) (iteratedFDeriv ℝ 1 F z) (fun _ => t⁻¹ • u)
    (fun _ => ht')).trans (sharp_le_of_fieldJet hh hj (by decide))
  simp only [iteratedFDeriv_one_apply,map_smul,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr ht.le),pow_one,Nat.factorial_one,Nat.cast_one,div_one] at hh'
  exact (inv_mul_le_iff₀ ht).mp ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh')

lemma unit_limit (A : D.Dynamics P ε) (k : ℕ) (B X : Finset Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    Converges A fun i => unitMark A i.2.val.1 i.2.val.2 (i.1+k) B X φ := by
  unfold unitMark Ins.unitA
  refine Converges.sum _ fun a _ => Converges.mul
    (Converges.prod _ fun x _ => Converges.cexp (Converges.neg ?_))
    (Converges.prod _ fun Y _ => ?_)
  · by_cases hx : ({x} : Finset Blk) ⊆ X
    · simp only [readAt,dif_pos hx,potentialAt]
      exact potential_limit (g_limit A k) (m_limit A k) _ _
    simp only [readAt,dif_neg hx]; exact Converges.const _
  · by_cases hy : Y ⊆ X
    · simp only [readAt,dif_pos hy]; exact bulk_limit A k _ _
    simp only [readAt,dif_neg hy]; exact Converges.const _

lemma offset_distance (A : D.Dynamics P ε) (hf : BoundedTest R M f) {d n : ℕ} (hd : d ≤ n)
    (X : Finset Blk) :
    directionNorm A.S.rg.σ A.S.rg.hσ X
      (restrictSmooth _ _ _ (offset A n f) - restrictSmooth _ _ _ (offset A d f)) ≤
        D.massD [] * ((P.L:ℝ)^d)^(2*scalingDimension ε-3) * M := by
  have hm := hf.2.1
  have hu := D.massD_nonneg []
  rw [← map_sub]
  refine directionNorm_restrict_le _ (by positivity) fun x _ => C2_le _ (by positivity)
    fun a ha y _ => ?_
  have h := hf.2.2 a (mem_mi.mpr (by omega))
  simp_rw [pa_wd] at h
  rw [pa_wd]
  exact H_tail D (dim_lower A) P.L1.le (dim_upper A) hd _ hm h y

def first (A : D.Dynamics P ε) (B : Finset Blk) (f : Test) (i : Index A) :=
  move A (offset A i.1 f) (unitMark A i.2.val.1 i.2.val.2 i.1 B)

theorem first_limit (A : D.Dynamics P ε) (he : P.A*ε ≤ 1) (hf : BoundedTest R M f)
    (hR : R+2 ≤ (r:ℝ)) (X : Finset Blk) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    Converges A (fun i => first A (blocks r) f i X φ) := by
  have hb := blocks_poly P.odd.pos r
  have h (i : Index A) := unit_bound i.2.property.1 he i.1 hb
  by_cases hx : IsPoly P.L 0 X
  swap
  · exact (Converges.const 0).congr fun i => ((h i).1.1 X hx _).symm
  let y := fun n => φ + restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)
  let G := largeReg (2*P.κ) φ * shiftCost D P.κ M r
  let B := unitCost P.L (blocks r) (bulkCost A)
  have hG (n) : largeReg P.κ (y n) ≤ G :=
    (largeReg_add_le P.κp.le φ _).trans (mul_le_mul_of_nonneg_left
      (offset_reg A n hf hR hx.2) (Real.exp_pos _).le)
  have hp := zero_lt_one.trans P.L1
  let t := fun d : ℕ => (D.massD [] * M + 1) * ((P.L:ℝ)^d)^(2*scalingDimension ε-3)
  have ht : Tendsto t atTop (𝓝 0) := by
    have hq := Real.rpow_lt_one_of_one_lt_of_neg P.L1
      (by linarith [dim_upper A] : 2*scalingDimension ε-3 < 0)
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul (D.massD [] * M+1)
    rw [mul_zero] at H
    exact H.congr fun i => by rw [← Real.rpow_mul_natCast hp.le,mul_comm _ (i:ℝ),
      Real.rpow_natCast_mul hp.le]
  apply Converges.approx
  intro δ hδ
  obtain ⟨d,hd⟩ := ((ht.mul_const (A.S.rg.h⁻¹ * (B*G))).eventually_le_const
    (by simpa using hδ)).exists
  refine ⟨_,unit_limit A 0 (blocks r) X (y d),?_⟩
  filter_upwards [(show Tendsto (fun i : Index A => i.1) (uv A) atTop from tendsto_fst).eventually
    (eventually_ge_atTop d)] with i hi
  have hu := D.massD_nonneg []
  have hm := hf.2.1
  have ht' : 0 < t d := by unfold t; positivity
  have hv := (le_polymerNorm P.odd.pos le_rfl hx (fun X => fieldNorm A.S.rg.h P.κ
    (unitMark A i.2.val.1 i.2.val.2 i.1 (blocks r) X))).trans (h i).2
  refine le_trans ?_ hd
  refine jet_lipschitz ((h i).1.2.2 X) (h_positive A) P.κp.le
    (by unfold unitCost; positivity) hv (hG d) (hG i.1) ht' ?_
  unfold y
  rw [add_sub_add_left_eq_sub]
  refine (offset_distance A hf hi X).trans ?_
  unfold t
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end
end ConformalPhi4.Limit
