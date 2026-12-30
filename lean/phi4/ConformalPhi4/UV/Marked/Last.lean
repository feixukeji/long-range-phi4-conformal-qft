import ConformalPhi4.UV.Marked.Factors

/-! 固定观察层的两种闭合方式。高斯因子只需控制比值，
参考侧的上界无需移动 ε 的阈值。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}
variable {n j r s d : ℕ} {u v : ℕ → Sm}
open BMS.Layers Polymer Extraction Ins
variable {B Y : Finset Blk}

lemma short_zero (H : Ready W w e) (O : Orbit P e) (n j : ℕ) (f : Test) :
    shortValue H O n 0 j f = Real.exp (varianceAt H O n n f / 2) * innerFactor H O f n j := by
  rw [shortValue,prefix_gas_eq]
  simp only [gain,one_pow,one_mul,source_eq]
  rfl

lemma with_exp {ι : Type*} {l : Filter ι} {a b x y : ι → ℝ} {C K : ℝ}
    (ht : Tendsto (fun i => a i - b i) l (𝓝 0))
    (hf : Tendsto (fun i => x i - y i) l (𝓝 0))
    (hc : ∀ i, |Real.exp (b i)| ≤ C) (hy : ∀ i, |y i| ≤ K) :
    Tendsto (fun i => Real.exp (a i) * x i - Real.exp (b i) * y i) l (𝓝 0) := by
  have hu := ht.rexp
  rw [Real.exp_zero] at hu
  have hw := hu.sub_const 1
  rw [sub_self] at hw
  have hv := hu.mul hf
  rw [mul_zero] at hv
  have hz := zero_mul_bounded hw (Eventually.of_forall hy)
  have hh := hv.add hz
  rw [zero_add] at hh
  refine (zero_mul_bounded hh (b := fun i => Real.exp (b i)) (Eventually.of_forall hc)).congr
    fun i => ?_
  rw [Real.exp_sub]
  field_simp
  ring

lemma ref_zero (A : D.Dynamics P e) (g μ : ℝ) (n r : ℕ) (f : Test) :
    Limit.laplace A g μ n 0 r f = Real.exp (Limit.variance D (scalingDimension e) P.L n 0 f / 2) *
      refFactor A g μ f r n := rfl

lemma Pair.gaussian (h : Pair O A g μ) (H : Ready W w e) (hf : HasCompactSupport f) :
    Tendsto (fun p => varianceAt H O p.1 p.1 f / 2 -
      Limit.variance D (scalingDimension e) P.L p.1 0 f / 2) depths (𝓝 0) := by
  obtain ⟨J,hj,_⟩ := h.shell
  have hu : Tendsto (fun n => varianceAt H O n n f -
      Limit.variance D (scalingDimension e) P.L n 0 f) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [variance_gap H hj h.smooth hf (half_pos hd)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (hn 0).trans_lt (half_lt_self hd)
  have hv := (hu.comp depths_fst).div_const 2
  simp only [Function.comp_apply,sub_div,zero_div] at hv
  exact hv

lemma ref_gain_bound (A : D.Dynamics P e) (hf : BoundedTest R M f) (n : ℕ) :
    |Real.exp (Limit.variance D (scalingDimension e) P.L n 0 f / 2)| ≤
      Real.exp (Limit.varianceCost D M (testMass R M) / 2) := by
  have h := Limit.variance_bound D (dim_lower A) P.L1 (dim_upper A) hf.compact hf.mass hf.sup n 0
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans h) (by norm_num)

theorem Pair.at_zero (h : Pair O A g μ) (H : Ready W w e) (room : Volume.TerminalRoom A)
    (hs : P.starCost * e^(9/4:ℝ) ≤ 1)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) :
    Tendsto (fun p => shortValue H O p.1 0 p.2 f - Limit.laplace A g μ p.1 0 r f)
      depths (𝓝 0) := by
  let a := fun n => varianceAt H O n n f / 2
  let b := fun n => Limit.variance D (scalingDimension e) P.L n 0 f / 2
  simp only [short_zero,ref_zero]
  exact with_exp (ι := ℕ × ℕ) (l := depths) (a := fun p => a p.1) (b := fun p => b p.1)
    (x := fun p => innerFactor H O f p.1 p.2) (y := fun p => refFactor A g μ f r p.1)
    (h.gaussian H hf.compact) (h.factors H room hs hf hr) (fun p => ref_gain_bound A hf p.1)
    (fun p => (reference_tail h room hs hf hr (s := 0) (d := 0) le_rfl p.1).1)

theorem Pair.base (h : Pair O A g μ) (H : Ready W w e) (room : Volume.TerminalRoom A)
    (hs : P.starCost * e^(9/4:ℝ) ≤ 1) (hu : SingleFormula D P e) :
    BaseComparison H O D g μ := by
  intro f hf δ hd
  obtain ⟨R,M,hM⟩ := boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_ge (R+2)
  have ht := Metric.tendsto_nhds.mp (h.at_zero H room hs hM hr) _ (half_pos hd)
  rw [depths,eventually_curry_iff] at ht
  filter_upwards [ht] with n hn
  choose u hv using fun q => D.exists_cut (scalingDimension e) P.odd.pos h.pos μ n 0 q
  have hl := fixed_laplace hu h.crit h.pos n 0 hf (encloses_blocks hr hM.1) hv
  change Tendsto (fun q => Abstract.lap (u q) f) atTop (𝓝 _) at hl
  filter_upwards [Metric.tendsto_nhds.mp hl _ (half_pos hd)] with q hq π hπ
  filter_upwards [hn] with j hj
  rw [Real.dist_eq,sub_zero] at hj
  rw [Real.dist_eq,abs_sub_comm] at hq
  rw [hπ.unique (hv q)]
  exact (abs_sub_le _ _ _).trans ((add_le_add hj.le hq.le).trans_eq (add_halves _))

theorem lastScale (D : DCutoff) (t : ℝ → ℝ) (hp : ComparisonPlan P) :
    LastScale D t P := by
  filter_upwards [single_eventually hp,Volume.terminal_uniform hp.medium,
    ev_pow P.starCost (9/4) (by norm_num)] with ε hu hm hs
  intro W w H O hd _ _ ht B m g hc htr
  have h : Pair O B g m := by
    refine ⟨hc,B.S.pos,htr,H.unit,hd,?_⟩
    obtain ⟨he,_⟩ := htr
    exact ⟨_,reference_reindex ht hd B he,(Transport.data he B.J).2.1⟩
  exact h.base H (hm _ B) hs (hu _)

end
end ConformalPhi4.Flow.FC.UV.Marked
