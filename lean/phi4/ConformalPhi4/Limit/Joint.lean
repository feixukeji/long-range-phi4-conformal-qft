import ConformalPhi4.Limit.Iteration

/-! 命题 4.1 的共同极限。固定测试时允许临界耦合随 n 和 m 改变。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M T C H K : ℝ} {A : D.Dynamics P ε} {r : ℕ} {f : Test}

theorem scalar_limit (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (he : P.A*ε ≤ 1) (hs : P.starCost*ε^(9/4:ℝ) ≤ 1)
    (hu : 27 * bulkCost A ≤ Real.log 2)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hd : ∀ k (i : Index A), 1/8 ≤ (amplitude A i.2.val.1 i.2.val.2
      (i.1+(r+1)+k) (units A (r+1) k i)).re) (k : ℕ) :
    Converges A fun i => scalar A i.2.val.1 i.2.val.2 i.1 r f k := by
  induction k with
  | zero => simp only [scalar]; exact Converges.const _
  | succ k ih =>
    have hT : 0 ≤ T := (integral_nonneg fun _ => abs_nonneg _).trans ht
    have hw := sources_limit (A := A) src sh he hs hf hr ht hH hC (r+1+k)
    have hv := units_limit src sh he hs hu hT hH hC (r+1) k
    have hw' := amplitude_limit hw (r+1+k)
    have hv' := amplitude_limit hv (r+1+k)
    obtain ⟨a,ha⟩ := ih
    obtain ⟨u,hu⟩ := hv'
    obtain ⟨v,hv'⟩ := hw'
    have hne : u.re ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 1/8).trans_le
      (ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hu)
        (Eventually.of_forall fun i => by
          dsimp only [Function.comp_apply]; rw [← Nat.add_assoc]; exact hd k i)))
    have hnum := hv'.sub (ha.smul hu)
    have hlim := ha.add ((Complex.continuous_re.continuousAt.tendsto.comp hnum).div
      (Complex.continuous_re.continuousAt.tendsto.comp hu) hne)
    refine ⟨_,hlim.congr fun i => ?_⟩
    simp only [← Nat.add_assoc]
    rw [scalar]
    have h := amplitude_sub hw hv i (i.1+(r+1)+k)
      (scalar A i.2.val.1 i.2.val.2 i.1 r f k)
    exact congrArg (fun z : ℂ => scalar A i.2.val.1 i.2.val.2 i.1 r f k +
      z.re / (amplitude A i.2.val.1 i.2.val.2 (i.1+(r+1)+k) (units A (r+1) k i)).re) h.symm

abbrev joint (A : D.Dynamics P ε) := uv A ×ˢ (atTop : Filter ℕ)

lemma joint_indices (A : D.Dynamics P ε) :
    Tendsto (fun p : Index A × ℕ => (p.1.1,p.2)) (joint A) atTop := by
  rw [← prod_atTop_atTop_eq]
  exact (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd

lemma joint_of_approx {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ}
    (h : ∀ δ > (0:ℝ), ∃ z, ∀ᶠ i in l, |F i-z| < δ) :
    ∃ z, Tendsto F l (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance,Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  obtain ⟨z,hz⟩ := h (δ/2) (by positivity)
  filter_upwards [tendsto_fst.eventually hz,tendsto_snd.eventually hz] with p h₁ h₂
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (abs_sub_le _ z _).trans_lt (by rw [abs_sub_comm z]; linarith)

variable (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
  (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))
include h hm hK hl hw hw'

theorem Input.joint_bracket :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ {R M : ℝ} {f : Test},
    BoundedTest R M f → ∀ r : ℕ, R+2 ≤ (r:ℝ) → ∃ z, Tendsto
      (fun p : Index A × ℕ => bracket A p.1.2.val.1 p.1.2.val.2 p.1.1 r f p.2)
        (joint A) (𝓝 z) := by
  obtain ⟨U,hU⟩ := hm.source
  obtain ⟨C,hC,hsh⟩ := hm.shift
  filter_upwards [h.source hm hK hl hw hw',h.approximation hm hK hl hw hw',hU,hsh,
    eventually_budget P D] with ε hs ha hU hsh he
  intro A R M f hf r hr
  obtain ⟨F,_,hF⟩ := ha A R M hf.2.1 r hr
  obtain ⟨_,_,_,h'⟩ := hs A R M hf.2.1
  have hT : 0 ≤ testMass R M := (integral_nonneg fun _ => abs_nonneg _).trans hf.mass
  obtain ⟨hp,src⟩ := hU _ hT
  have hlim := scalar_limit src hsh he.1 he.2.1 (he.2.2 A) hf hr hf.mass hp.le hC.le
    (fun k i => by
      obtain ⟨_,_,_,_,h₀⟩ := h' r hr _ _ i.2.property.1 i.2.property.2 i.1 f hf
      exact (h₀ k).2.1)
  have hb := budget A le_rfl
  apply joint_of_approx
  intro δ hδ
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.rp.le hb.lt).const_mul F
  rw [mul_zero] at hz
  obtain ⟨k,hk⟩ := (hz.eventually_lt_const (half_pos hδ)).exists
  obtain ⟨z,hz⟩ := hlim k
  refine ⟨z,?_⟩
  filter_upwards [tendsto_snd.eventually (eventually_ge_atTop (r+1+k)),
    tendsto_fst.eventually (Metric.tendsto_nhds.mp hz _ (half_pos hδ))] with p h₁ h₂
  have h₃ := hF _ _ p.1.2.property.1 p.1.2.property.2 p.1.1 f hf k p.2 h₁
  rw [Real.dist_eq] at h₂
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (h₃.trans_lt hk) h₂).trans_eq (add_halves _))

set_option maxHeartbeats 1000000 in
theorem Input.joint_laplace :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∃ Z : Test → ℝ,
      ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∃ k : ℕ,
      ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ n ≥ k, ∀ m ≥ k,
        ∀ u : ℕ → Law, (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
        |volTransform u f - Z f| < δ := by
  filter_upwards [h.joint_bracket hm hK hl hw hw',h.single] with ε hj hv
  intro A
  have e (f : Test) : ∃ z : ℝ, HasCompactSupport f → ∀ δ > (0:ℝ), ∃ k : ℕ,
      ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ n ≥ k, ∀ m ≥ k,
        ∀ u : ℕ → Law, (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
        |volTransform u f - z| < δ := by
    by_cases hf : HasCompactSupport f
    swap
    · exact ⟨0,fun h => (hf h).elim⟩
    obtain ⟨R,M,hM⟩ := boundedTest_of_compact hf
    obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
    obtain ⟨z,hz⟩ := hj A hM r hr.le
    obtain ⟨y,hy,_⟩ := variance_joint D (dim_lower A) P.L1 (dim_upper A) hf hM.mass hM.sup
    have ht := (((hy.comp (joint_indices A)).div_const 2).rexp).mul hz
    refine ⟨Real.exp (y/2)*z,fun _ δ hδ => ?_⟩
    obtain ⟨V,hV,S,hS,hsub⟩ := Filter.mem_prod_iff.mp (Metric.tendsto_nhds.mp ht δ hδ)
    obtain ⟨U,hU,W,hW,hsub'⟩ := Filter.mem_prod_iff.mp hV
    obtain ⟨i,hi⟩ := mem_atTop_sets.mp hU
    obtain ⟨j,hj⟩ := mem_atTop_sets.mp hS
    rw [Filter.mem_top] at hW
    refine ⟨max i j,fun g μ hc hg n hn m hm u hu => ?_⟩
    let t : Tuned A := ⟨(g,μ),hc,hg⟩
    have hs : ((n,t),m) ∈ V ×ˢ S :=
      ⟨hsub' ⟨hi n ((le_max_left ..).trans hn),by rw [hW]; trivial⟩,
        hj m ((le_max_right ..).trans hm)⟩
    have eq : volTransform u f = laplace A g μ n m r f :=
      (fixed_laplace hv hc hg n m hf (encloses_blocks hr.le hM.1) hu).limUnder_eq
    rw [eq,← Real.dist_eq]
    have result := hsub hs
    exact result
  choose Z hZ using e
  exact ⟨Z,hZ⟩

end
end ConformalPhi4.Limit
