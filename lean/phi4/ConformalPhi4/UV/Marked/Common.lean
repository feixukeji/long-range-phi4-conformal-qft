import ConformalPhi4.UV.Marked.Trace

/-! 逐层的两列标量趋于同一个有限极限。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical

def Same {E : Type*} [TopologicalSpace E] (u v : ℕ → E) :=
  ∃ x, Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 x)

namespace Same
variable {E G : Type*} [TopologicalSpace E] [TopologicalSpace G] {u v : ℕ → E}

lemma const (x : E) : Same (fun _ => x) (fun _ => x) :=
  ⟨x,tendsto_const_nhds,tendsto_const_nhds⟩

lemma comp (h : Same u v) {f : E → G} (hf : Continuous f) :
    Same (fun i => f (u i)) (fun i => f (v i)) :=
  ⟨_,(hf.tendsto _).comp h.choose_spec.1,(hf.tendsto _).comp h.choose_spec.2⟩

lemma pair {u' v' : ℕ → G} (h : Same u v) (k : Same u' v') :
    Same (fun n => (u n,u' n)) (fun n => (v n,v' n)) :=
  ⟨_,h.choose_spec.1.prodMk_nhds k.choose_spec.1,h.choose_spec.2.prodMk_nhds k.choose_spec.2⟩

lemma prod {ι : Type*} [CommMonoid E] [ContinuousMul E]
    (S : Finset ι) {U V : ℕ → ι → E} (h : ∀ x ∈ S, Same (fun i => U i x) (fun i => V i x)) :
    Same (fun i => ∏ x ∈ S, U i x) (fun i => ∏ x ∈ S, V i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using const (1:E)
  | @insert x S hx ih =>
    simp only [prod_insert hx]
    exact ((h x (mem_insert_self ..)).pair (ih fun y hy => h _ (mem_insert_of_mem hy))).comp
      (f := fun p => p.1*p.2) (by fun_prop)

lemma sum {ι : Type*} [AddCommMonoid E] [ContinuousAdd E]
    (S : Finset ι) {U V : ℕ → ι → E} (h : ∀ x ∈ S, Same (fun i => U i x) (fun i => V i x)) :
    Same (fun i => ∑ x ∈ S, U i x) (fun i => ∑ x ∈ S, V i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using const (0:E)
  | @insert x S hx ih =>
    simp only [sum_insert hx]
    exact ((h x (mem_insert_self ..)).pair (ih fun y hy => h _ (mem_insert_of_mem hy))).comp
      (f := fun p => p.1+p.2) (by fun_prop)

lemma of_near {F : Type*} [NormedAddCommGroup F] {x y : ℕ → F}
    (hy : ∃ c, Tendsto y atTop (𝓝 c))
    (hx : ∀ δ > (0:ℝ), ∀ᶠ i in atTop, ‖x i-y i‖ ≤ δ) : Same x y := by
  obtain ⟨c,hc⟩ := hy
  have ht : Tendsto (fun i => x i - y i) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hd
    filter_upwards [hx _ (half_pos hd)] with i hi
    rw [dist_zero_right]
    exact hi.trans_lt (half_lt_self hd)
  refine ⟨c,?_,hc⟩
  simpa using ht.add hc

lemma integral {x y : ℕ → E3 → ℝ} (a : Blk)
    (h : ∀ z, Same (fun k => x k z) (fun k => y k z))
    (hx : ∀ k, Continuous (x k)) (hy : ∀ k, Continuous (y k))
    {B : ℝ} (hb : ∀ k z, |x k z| ≤ B ∧ |y k z| ≤ B) :
    Same (fun k => ∫ z in cb a, x k z) (fun k => ∫ z in cb a, y k z) := by
  choose F hx' hy' using h
  have hi : IntegrableOn (fun _ : E3 => B) (cb a) := integrableOn_const (by simp [cb_vol])
  exact ⟨∫ z in cb a, F z,
    tendsto_integral_of_dominated_convergence _ (fun k => (hx k).aestronglyMeasurable) hi
      (fun k => ae_of_all _ fun z => (hb k z).1) (ae_of_all _ hx'),
    tendsto_integral_of_dominated_convergence _ (fun k => (hy k).aestronglyMeasurable) hi
      (fun k => ae_of_all _ fun z => (hb k z).2) (ae_of_all _ hy')⟩

end Same

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}

structure Pair (O : Orbit P e) (A : D.Dynamics P e) (g μ : ℝ) : Prop where
  crit : A.Critical g μ
  pos : 0 < g
  tr : Tracks O A g μ
  unit : P.A*e ≤ 1
  smooth : O.S.D.g = D.bump
  shell : ∃ J, ReferenceShell O D J ∧ J.D.C = A.J.D.C

lemma along {Y : Type*} [TopologicalSpace Y] {F : Index A → Y} (h : Converges A F)
    (hc : A.Critical g μ) (hg : 0 < g) :
    ∃ b, Tendsto (fun n => F (n,⟨(g,μ),hc,hg⟩)) atTop (𝓝 b) :=
  ⟨_,h.choose_spec.comp (tendsto_id.prodMk (show Tendsto
    (fun _ : ℕ => (⟨(g,μ),hc,hg⟩ : Tuned A)) atTop ⊤ from tendsto_top))⟩

lemma Pair.quartic (h : Pair O A g μ) :
    Same O.gk (Volume.quartic A g μ) := by
  obtain ⟨b,hb⟩ := along (g_limit A 0) h.crit h.pos
  refine Same.of_near ⟨b.re,?_⟩ ?_
  · apply (Complex.continuous_re.tendsto b |>.comp hb).congr
    intro k
    change (A.input g μ k).g.re = _
    rw [← Volume.quartic_eq,Complex.ofReal_re]
  intro δ hd
  filter_upwards [separated h.tr hd] with n hn
  have he := hn.1
  rw [O.xg,← Volume.quartic_eq,← Complex.ofReal_sub,Complex.norm_real] at he
  exact he

lemma Pair.mass (h : Pair O A g μ) :
    Same O.μk (Volume.massTerm A g μ) := by
  obtain ⟨b,hb⟩ := along (m_limit A 0) h.crit h.pos
  refine Same.of_near ⟨b.re,?_⟩ ?_
  · exact (Complex.continuous_re.tendsto _).comp hb
  intro δ hd
  filter_upwards [separated h.tr hd] with n hn
  have he := hn.2.1
  rw [O.xm,← Volume.massTerm_eq,← Complex.ofReal_sub,Complex.norm_real] at he
  exact he

lemma Pair.wick (h : Pair O A g μ) :
    Same O.ck (fun _ => (A.J.D.C:E3 → ℝ) 0) := by
  obtain ⟨J,hj,he⟩ := h.shell
  refine Same.of_near ⟨_,tendsto_const_nhds⟩ fun δ hd => ?_
  filter_upwards [eventually_gt_atTop 0,(Bulk.decay O (N.U*(1+N.W))).eventually_le_const hd]
    with k hk hh
  rw [← he]
  exact ((hj.covariance h.smooth hk.ne').nC 0).trans hh

def refV (A : D.Dynamics P e) (g μ : ℝ) (k : ℕ) (x : Blk) (φ : Sm) :=
  ∫ y in cb x, wc (Volume.quartic A g μ k) (Volume.massTerm A g μ k) ((A.J.D.C:E3 → ℝ) 0)
    ((φ : E3 → ℝ) y)

lemma same_bound {x y : ℕ → ℝ} (h : Same x y) :
    ∃ B ≥ (0:ℝ), ∀ k, |x k| ≤ B ∧ |y k| ≤ B := by
  obtain ⟨_,hu,hv⟩ := h
  obtain ⟨a,ha⟩ := hu.abs.bddAbove_range
  obtain ⟨b,hb⟩ := hv.abs.bddAbove_range
  exact ⟨max 0 (max a b),le_max_left ..,fun k =>
    ⟨(ha (Set.mem_range_self k)).trans ((le_max_left ..).trans (le_max_right ..)),
     (hb (Set.mem_range_self k)).trans ((le_max_right ..).trans (le_max_right ..))⟩⟩

lemma Pair.potential (h : Pair O A g μ) {u v : ℕ → Sm}
    (hu : ∀ y, Same (fun k => (u k:E3 → ℝ) y) (fun k => (v k:E3 → ℝ) y))
    (hm : ∀ k z, |(u k:E3 → ℝ) z| ≤ M ∧ |(v k:E3 → ℝ) z| ≤ M)
    {x : Blk} (hx : x.lev = 0) :
    Same (fun k => O.fineV k x (u k)) (fun k => refV A g μ k x (v k)) := by
  have he (k) : O.fineV k x (u k) = ∫ y in cb x,
      wc (O.gk k) (O.μk k) (O.ck k) ((u k:E3 → ℝ) y) := by
    rw [Orbit.fineV,O.loc_norm hx,Orbit.scale,lv_zero]
  simp_rw [he,refV]
  obtain ⟨B,hB,hb⟩ := same_bound h.quartic
  obtain ⟨C,hC,hc⟩ := same_bound h.mass
  obtain ⟨T,hT,ht⟩ := same_bound h.wick
  have hM := (abs_nonneg _).trans (hm 0 0).1
  let Q := fun z : ℝ × ℝ × ℝ × ℝ => wc z.1 z.2.1 z.2.2.1 z.2.2.2
  have hq : Continuous Q := by unfold Q wc; fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -B) (b := B) |>.prod
    (isCompact_Icc (a := -C) (b := C) |>.prod
      (isCompact_Icc (a := -T) (b := T) |>.prod (isCompact_Icc (a := -M) (b := M))))).exists_bound_of_continuousOn hq.continuousOn
  refine Same.integral x (B := K) (fun z => ?_) (fun k => ?_) (fun k => ?_) (fun k z => ?_)
  · exact (h.quartic.pair (h.mass.pair (h.wick.pair (hu z)))).comp hq
  · unfold wc; have := sm_cont (u k); fun_prop
  · unfold wc; have := sm_cont (v k); fun_prop
  exact ⟨hK (O.gk k,O.μk k,O.ck k,(u k:E3 → ℝ) z) ⟨abs_le.mp (hb k).1,abs_le.mp (hc k).1,abs_le.mp (ht k).1,abs_le.mp (hm k z).1⟩,
    hK (Volume.quartic A g μ k,Volume.massTerm A g μ k,(A.J.D.C:E3 → ℝ) 0,(v k:E3 → ℝ) z) ⟨abs_le.mp (hb k).2,abs_le.mp (hc k).2,abs_le.mp (ht k).2,abs_le.mp (hm k z).2⟩⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
