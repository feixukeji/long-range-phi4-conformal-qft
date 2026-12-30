import ConformalQFT.RadialGapDiagonal

/-! Approximate a tuple by separated, compactly supported monomials. The
constants in the marked bounds may depend on each approximant. The closed
semigroup bound has no such constant. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology Set ConformalPhi4
open scoped InnerProductSpace
open KernelRP (radius radius_pos radius_limit)
open Mark (Channel)
noncomputable section
set_option maxHeartbeats 1900000

def bump (x : R3) (k : ℕ) : ContDiffBump x :=
  ⟨radius k / 2, radius k, half_pos (radius_pos k), half_lt_self (radius_pos k)⟩

def nearTest (x : Tuple) (k : ℕ) (i : Fin x.n) : Test :=
  ((bump (x.x i) k).hasCompactSupport_normed (μ := volume)).toSchwartzMap
    (bump (x.x i) k).contDiff_normed

lemma near_support (x : Tuple) (k : ℕ) (i : Fin x.n) {y : R3}
    (hy : y ∈ tsupport (nearTest x k i)) : dist y (x.x i) ≤ radius k := by
  change y ∈ tsupport ((bump (x.x i) k).normed volume) at hy
  rw [ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall] at hy
  exact hy

lemma near_mass (x : Tuple) (k : ℕ) : ∫ z, weight (nearTest x k) z = 1 := by
  unfold weight
  rw [integral_fintype_prod_volume_eq_prod (fun i => ⇑(nearTest x k i))]
  exact Finset.prod_eq_one fun i _ => (bump (x.x i) k).integral_normed

lemma near_nn (x : Tuple) (k : ℕ) (z) : 0 ≤ weight (nearTest x k) z :=
  Finset.prod_nonneg (s := Finset.univ) fun i _ =>
    (bump (x.x i) k).nonneg_normed (μ := volume) (z i)

def SeparatedTests {n : ℕ} (b δ : ℝ) (u : Fin n → Test) : Prop :=
  Nice u ∧ (∀ i, ∀ y ∈ tsupport (u i), ‖y‖ < b) ∧
    ∀ i j, i ≠ j → ∀ y ∈ tsupport (u i), ∀ z ∈ tsupport (u j), δ ≤ ‖y-z‖

lemma near_separated {x : Tuple} {b : ℝ} (hb : b ≤ 1) (hx : ∀ i, ‖x.x i‖ < b) :
    ∀ᶠ k in atTop, SeparatedTests b (radius k) (nearTest x k) := by
  have h₁ : ∀ᶠ k in atTop, ∀ i, radius k < ‖x.x i‖ ∧ radius k < b - ‖x.x i‖ :=
    eventually_all.mpr fun i => (radius_limit.eventually_lt_const (x.inside i).1).and
      (radius_limit.eventually_lt_const (sub_pos.mpr (hx i)))
  have h₂ : ∀ᶠ k in atTop, ∀ i j, i ≠ j → radius k < dist (x.x i) (x.x j)/3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    exact (radius_limit.eventually_lt_const (div_pos
      (dist_pos.mpr (x.distinct.ne h)) (by norm_num : (0:ℝ) < 3))).mono fun _ h _ => h
  filter_upwards [h₁,h₂] with k h₁ h₂
  have hc : Compact (nearTest x k) := fun i => (bump (x.x i) k).hasCompactSupport_normed
  have h₀ (i) : (0:R3) ∉ tsupport (nearTest x k i) := by
    intro h
    have hh := near_support x k i h
    rw [dist_zero_left] at hh
    exact (h₁ i).1.not_ge hh
  have hin (i) (y) (hy : y ∈ tsupport (nearTest x k i)) : ‖y‖ < b := by
    have ht := dist_triangle y (x.x i) 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith [(h₁ i).2,near_support x k i hy]
  have hsep (i j) (hij : i ≠ j) (y) (hy : y ∈ tsupport (nearTest x k i))
      (z) (hz : z ∈ tsupport (nearTest x k j)) : radius k ≤ ‖y-z‖ := by
    rw [← dist_eq_norm]
    linarith [h₂ i j hij,near_support x k i hy,near_support x k j hz,
      dist_comm y (x.x i),dist_triangle4 (x.x i) y z (x.x j)]
  refine ⟨⟨hc,h₀,fun z hz => ?_⟩,hin,hsep⟩
  refine ⟨fun i j e => ?_,fun i => ⟨norm_pos_iff.mpr fun e =>
    h₀ i (e ▸ hz i (mem_univ _)),(hin i _ (hz i (mem_univ _))).trans_le hb⟩⟩
  by_contra hij
  have ha := hsep i j hij _ (hz i (mem_univ _)) _ (hz j (mem_univ _))
  rw [e,sub_self,norm_zero] at ha
  exact (radius_pos k).not_ge ha

lemma near_good {x : Tuple} (hx : Central x) :
    ∀ᶠ k in atTop, Nice (nearTest x k) ∧ Mark.Window (radius k) (nearTest x k) := by
  filter_upwards [near_separated (x := x) (b := 1/8) (by norm_num) hx] with k hk
  refine ⟨hk.1,hk.1.1,fun z hz => ?_⟩
  have h (i) := weight_support hz i (mem_univ i)
  exact ⟨fun i => hk.2.1 i _ (h i),fun i j hij => hk.2.2 i j hij _ (h i) _ (h j)⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Δ : ℝ} {ν : Law} {S : Moments} {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}

theorem Realizes.near_limit (h : Realizes Δ S V D R F) (hs : HasPointwiseCorrelations ν S)
    {x : Tuple} (hx : Central x) : Tendsto (fun k => wave V (nearTest x k)) atTop (𝓝 (V x)) := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  have ho : x.x ∈ interiorList x.n := ⟨x.distinct,x.inside⟩
  have ht := point_continuous hs h.2.1 ho
  have he : point V x.x = V x := point_at V ho
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ht (ε/2) (half_pos hε)
  filter_upwards [near_good hx,radius_limit.eventually_lt_const hδ] with k hk hk'
  let w := weight (nearTest x k)
  have hi : Integrable w := weight_int _
  have hi' : Integrable (fun z => (w z : ℂ) • V x) := hi.ofReal.smul_const _
  have hc : (∫ z, (w z : ℂ) • V x) = V x := by
    rw [integral_smul_const,integral_complex_ofReal,show (∫ z, w z) = 1 from near_mass x k,
      Complex.ofReal_one,one_smul]
  rw [dist_eq_norm,wave]
  calc
    _ = ‖∫ z, (weighted V (nearTest x k) z - (w z : ℂ) • V x)‖ := by
      rw [integral_sub (h.weighted_int hs hk.1) hi',hc]
    _ ≤ ∫ z, w z * (ε/2) := by
      refine norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ fun z => ?_)
      change ‖(w z : ℂ) • point V z - (w z : ℂ) • V x‖ ≤ w z * _
      rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (near_nn x k z)]
      by_cases hz : w z = 0
      · change weight (nearTest x k) z = 0 at hz
        simp [w,hz]
      have hz' : dist z x.x ≤ radius k := (dist_pi_le_iff (radius_pos k).le).mpr
        fun i => near_support x k i (weight_support hz i (mem_univ _))
      exact mul_le_mul_of_nonneg_left (by rw [← he,← dist_eq_norm]; exact (hd (hz'.trans_lt hk')).le)
        (near_nn x k z)
    _ < ε := by
      rw [integral_mul_const,show (∫ z, w z) = 1 from near_mass x k,one_mul]
      exact half_lt_self hε

lemma Realizes.eq_zero_of_time (h : Realizes Δ S V D R F) {t : ℝ} (ht : 0 ≤ t)
    {w : H} (hw : D t w = 0) : w = 0 := by
  let s (k : ℕ) := t * (1/2:ℝ)^k
  have hn (k) : 0 ≤ s k := by unfold s; positivity
  have hz (k) : D (s k) w = 0 := by
    induction k with
    | zero => simpa [s] using hw
    | succ k ih =>
      have hh := h.inner_double _ (hn (k+1)) w
      rw [show s (k+1) + s (k+1) = s k by unfold s; rw [pow_succ]; ring,
        ih,inner_zero_right,norm_zero] at hh
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)
  have hs : Tendsto s atTop (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hn⟩
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul t
  have hh : Tendsto (fun k => D (s k) w) atTop (𝓝 (D 0 w)) :=
    ((h.2.2.2.2.1 w) 0 self_mem_Ici).tendsto.comp hs
  rw [h.2.2.2.2.2.2.1] at hh
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr fun k => (hz k).symm)

/-- In every smaller ball the products with mutually separated compact
supports avoiding the origin, including the empty product, are total. -/
theorem Realizes.small_ball_dense (h : Realizes Δ S V D R F)
    (hs : HasPointwiseCorrelations ν S) {b : ℝ} (hb : 0 < b) :
    Dense (Submodule.span ℂ {w : H | ∃ (n : ℕ) (u : Fin n → Test) (δ : ℝ),
      0 < δ ∧ SeparatedTests b δ u ∧ wave V u = w} : Set H) := by
  let K := Submodule.span ℂ {w : H | ∃ (n : ℕ) (u : Fin n → Test) (δ : ℝ),
    0 < δ ∧ SeparatedTests b δ u ∧ wave V u = w}
  suffices K.topologicalClosure = ⊤ by
    change ∀ w : H, w ∈ K.topologicalClosure
    rw [this]
    exact fun _ => Submodule.mem_top
  rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
  intro w hw
  let a := min b (1/8)
  have ha : 0 < a := lt_min hb (by norm_num)
  have ht : 0 ≤ -Real.log a :=
    neg_nonneg.mpr (Real.log_nonpos ha.le ((min_le_right ..).trans (by norm_num)))
  apply h.eq_zero_of_time ht
  refine ext_generators h.1 fun x => ?_
  let y := shrink x _ (radius_mem ht)
  have hy (i) : ‖y.x i‖ < a := by
    change ‖Real.exp (- -Real.log a) • x.x i‖ < a
    rw [neg_neg,Real.exp_log ha,norm_smul_of_nonneg ha.le]
    exact mul_lt_of_lt_one_right ha (x.inside i).2
  have hc : Central y := fun i => (hy i).trans_le (min_le_right ..)
  have he : ⟪w,V y⟫_ℂ = 0 := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) (h.near_limit hs hc)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [near_separated (x := y) (b := a)
      ((min_le_right ..).trans (by norm_num)) hy] with k hk
    exact ((K.mem_orthogonal' w).mp hw _ (Submodule.subset_span
      ⟨y.n,nearTest y k,radius k,radius_pos k,⟨hk.1,fun i z hz =>
        (hk.2.1 i z hz).trans_le (min_le_left ..),hk.2.2⟩,rfl⟩)).symm
  rw [← ContinuousLinearMap.adjoint_inner_right,(h.adjoint _ ht).adjoint_eq,h.on_tuple _ ht,
    inner_smul_right_eq_smul,he,smul_zero,inner_zero_left]

lemma Realizes.project_zero (h : Realizes Δ S V D R F) [IsProbabilityMeasure ν]
    (hs : HasPointwiseCorrelations ν S) (c : Channel) {x : Tuple} (hx : x.n = 0) :
    project c (V empty) R (V x) = 0 := by
  have he (z : Tuple) (hz : z.n = 0) : z = empty := by
    obtain ⟨n,z,hz',h⟩ := z
    change n = 0 at hz
    subst n
    unfold empty
    congr 1
    exact Subsingleton.elim ..
  rw [he x hx]
  cases c with
  | scalar => rw [project,h.omega hs,one_smul,sub_self]
  | spin j hj =>
    have hh (i) : R (mirror i) (V empty) = V empty := by
      rw [h.2.2.2.1,he (rotate (mirror i) empty) rfl]
    rw [project,hh,hh,hh,sub_self]

namespace Mark
open Flow Flow.FC BMS Volume DCutoff
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {Q : DCutoff}
    {ε g m C B : ℝ} {A : Q.Dynamics P ε} {U : PairPlan P}
    {G : Dynamics.Frame A g m C B} {K a : ℝ}

theorem fast_point (d : Limit.PointCase G U ν) (p : Point.Paths G K)
    [IsProbabilityMeasure (UV.amplify a ν)] (hs : HasPointwiseCorrelations (UV.amplify a ν) S)
    (h : Realizes (scalingDimension ε) S V D R F) {x : Tuple} (hx : Central x)
    (c : Channel) (hc : c.allowed x.n) (hγ : 0 < c.exponent (scalingDimension ε)) :
    project c (V empty) R (V x) ∈ h.fast hγ := by
  rcases Nat.eq_zero_or_pos x.n with h₀|hn
  · rw [h.project_zero hs c h₀]; exact (h.fast hγ).zero_mem
  refine (h.fast_closed hγ).mem_of_tendsto
    (((project_continuous c (V empty) R).tendsto _).comp (h.near_limit hs hx)) ?_
  filter_upwards [near_good hx] with k hk
  exact fast_wave d p hs h (radius_pos k) hn hk.1 hk.2 c hc hγ

end Mark
end
end ConformalQFT.Radial
