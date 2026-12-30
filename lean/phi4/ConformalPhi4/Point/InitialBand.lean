import ConformalPhi4.Point.MixedTerminal

/-! 精确识别自由指数以外的括号。采用支于单位球的固定源，第一次
粗化后源已在中心块中，后续每一步均可使用 mixed_terminal。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Limit
open Dynamics.Frame
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B t : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B} {ν : Law}

def fixedTest (D : DCutoff) (t : ℝ) : Test := t • localTest D
def coarseSource (D : DCutoff) (P : Plan N) (ε t : ℝ) :=
  BoxStep.nextSource P.L (scalingDimension ε) (fixedTest D t ∘ euclid)

def sourceMass (D : DCutoff) := mass (localTest D ∘ euclid)
lemma sourceMass_nn (D : DCutoff) : 0 ≤ sourceMass D := integral_nonneg fun _ => abs_nonneg _

lemma fixed_support (D : DCutoff) (t : ℝ) :
    tsupport (fixedTest D t) ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (fun x hx => Metric.mem_closedBall.mpr ?_) Metric.isClosed_closedBall
  rw [dist_zero_right]
  exact le_of_not_gt fun h => hx (mul_eq_zero_of_right t (D.support x (by linarith)))

lemma fixed_cs (D : DCutoff) (t : ℝ) : HasCompactSupport (fixedTest D t) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (fixed_support D t)

lemma fixed_mass (D : DCutoff) (ht : |t| ≤ 1) :
    mass (fixedTest D t ∘ euclid) ≤ sourceMass D := by
  have he : mass (fixedTest D t ∘ euclid) = |t| * sourceMass D := by
    unfold sourceMass mass
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => abs_mul ..)
  exact he.trans_le (mul_le_of_le_one_left (sourceMass_nn _) ht)

lemma coarse_mass (A : D.Dynamics P ε) (ht : |t| ≤ 1) :
    mass (coarseSource D P ε t) ≤ sourceMass D := by
  rw [coarseSource,BoxStep.scale_mass (zero_lt_one.trans P.L1)]
  exact (mul_le_of_le_one_left (show 0 ≤ mass (fixedTest D t ∘ euclid)
    from integral_nonneg fun _ => abs_nonneg _) (Initial.shell_bounds A).2.le).trans (fixed_mass D ht)

lemma coarse_located (D : DCutoff) (P : Plan N) (ε t : ℝ) :
    Located {Δ₀} (coarseSource D P ε t) := by
  have hf := (Initial.encloses_blocks (r := 3) (by norm_num) (fixed_support D t)).located (fixed_cs D t)
  refine ⟨(Initial.located_next hf P.odd (scalingDimension ε)).1,fun x hx =>
    ⟨_,Finset.mem_singleton_self _,mem_cube.mpr fun i => ?_⟩⟩
  have hy := Metric.mem_closedBall.mp (fixed_support D t
    (subset_tsupport _ (show euclid ((P.L:ℝ) • x) ∈ Function.support (fixedTest D t)
      from right_ne_zero_of_mul hx)))
  rw [dist_zero_right] at hy
  have hL : (2:ℝ) ≤ P.L := by exact_mod_cast (show 2 ≤ P.L by have := P.L180; omega)
  have hi : |(P.L:ℝ) * x i| ≤ 1 := (PiLp.norm_apply_le (euclid ((P.L:ℝ) • x)) i).trans hy
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hi
  simp only [Δ₀,Pi.zero_apply,Int.cast_zero,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_right hL (abs_nonneg (x i))]

lemma variance_fixed (D : DCutoff) (P : Plan N) (ε t : ℝ) (n m : ℕ) :
    variance D (scalingDimension ε) P.L n m (fixedTest D t) / 2 =
      t^2 * freePart D P ε n m := by
  unfold freePart variance
  have he (x : R3) :
      (∫ y, D.P (scalingDimension ε) ((P.L:ℝ)^m)⁻¹ ((P.L:ℝ)^n) (x-y) * fixedTest D t y) =
      t * ∫ y, D.P (scalingDimension ε) ((P.L:ℝ)^m)⁻¹ ((P.L:ℝ)^n) (x-y) * localTest D y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [he]
    simp only [fixedTest,smul_apply,smul_eq_mul]
    ring)

theorem bracket_eq (d : WardCase F U ν) (n m : ℕ) (t : ℝ) :
    bracket D P ε d.data.vol n m t =
      SourcePath.den A g μ n m 3 (fixedTest D t) := by
  let _ : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let f := fixedTest D t
  have hs := d.ready.2.2.2.1
  have h (q) : IsProbabilityMeasure (d.data.cut n m q) := by
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := d.data.witness n m q; exact hp
  have := (d.data.first n m).1
  have hh := cut_moments hs F.critical d.positive (d.data.witness n m)
  have he := (hh.identify (d.data.first n m).2).2 f (fixed_cs D t)
  have hb : Encloses (blocks 3) f := encloses_blocks (by norm_num) (fixed_support D t)
  have hu := hs A g μ d.positive F.critical n m f (fixed_cs D t) (blocks 3)
    (blocks_poly P.odd.pos 3) hb (Initial.offset A n f)
    (Initial.H_shift D (dim_lower A) P.L1.le n f) _ (d.data.witness n m)
  have hv := tendsto_nhds_unique (hh.2 f (fixed_cs D t)) hu
  change Abstract.lap _ f / _ = _
  rw [he,hv,transform,variance_fixed,mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    Limit.run,← Volume.propagated_eq]
  rfl

def bandOutput (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (t : ℝ) :=
  Initial.run A g μ n 3 (fixedTest D t) 1

theorem band_eq (d : WardCase F U ν) (n l : ℕ) (t : ℝ) (v : A.RealV)
    (hv : v.val.val = bandOutput A g μ n t) :
    bracket D P ε d.data.vol n (l+1) t =
      result A g μ (n+1) l (coarseSource D P ε t) v := by
  rw [bracket_eq d,SourcePath.den,Initial.run,propagate_first,result,hv,
    show n + (l+1) = n+1+l by omega]
  rfl

theorem fixed_ball (D : DCutoff) : ∃ M ≥ (0:ℝ), ∀ t : ℝ, |t| ≤ 1 →
    Initial.BoundedTest 1 M (fixedTest D t) := by
  obtain ⟨_,M,h⟩ := Initial.boundedTest_of_compact (localTest_cpt D)
  refine ⟨M,h.2.1,fun t ht => ⟨fixed_support D t,h.2.1,fun a ha x => ?_⟩⟩
  rw [show Initial.raw (fixedTest D t) = t • Initial.raw (localTest D) from rfl,map_smul]
  change |t * _| ≤ _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (h.2.2 a ha x)

theorem band_exists (D : DCutoff) (U : PairPlan P) :
    ∃ H ≥ (0:ℝ), ∀ {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B},
    F.Context U → ∀ n t, |t| ≤ 1 → ∃ v : A.RealV,
      v.val.val = bandOutput A g μ n t ∧ Anchored.size v.val ≤ H := by
  obtain ⟨M,hM,h⟩ := fixed_ball D
  let H := Initial.stepPrice U (sourceMass D) * Initial.startPrice D P M 3
  refine ⟨H,mul_nonneg (Initial.step_pos ..).le (Initial.start_pos ..).le,?_⟩
  intro ε g μ C B A F ctx n t ht
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  have hr : (1:ℝ)+2 ≤ (3:ℕ) := by norm_num
  obtain ⟨hv,hb,_,k,hk,hk'⟩ :=
    Initial.shifted_unit F.critical F.small.1.1 F.units h₀ (h t ht) hr n
  have hj := (Initial.encloses_blocks hr (fixed_support D t)).located (fixed_cs D t)
  rw [← hk] at hv hb
  have hx : Δ₀ ∈ Initial.nextRegion P.L (EndPoint.blocks 3) := by
    rw [← parent_origin P]
    exact next_mem P.L (Initial.mem_blocks.mpr (by simp))
  obtain ⟨v,he,_,hs⟩ := F.advance_bound ctx.ready (fixed_mass D ht) hk' hv
    (Initial.start_pos D P M 3).le hb hj n hx
  rw [hk] at he
  refine ⟨v,?_,hs.size_le⟩
  exact he

end
end ConformalPhi4.Point
