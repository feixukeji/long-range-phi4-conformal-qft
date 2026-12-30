import ConformalPhi4.Limit.IRJet

/-! 由末端带根表达式直接验证 Infrared.cost 和 Cut.lower 所需的极限。
这一估计与有限体积恒等式中下端的识别分开。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
open Abstract (Budget Source Infrared SmallEnd)
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ K R M C : ℝ} {A : D.Dynamics P ε} {r : ℕ} {f : Test}

lemma source_enlarge {s r B : ℝ} {c b e : ℕ → ℝ} (hs : 0 ≤ s)
    (h : Source K s r c b e) (hk : K ≤ B) : Source B s r c b e := by
  refine ⟨⟨h.nonneg,fun i => (h.increment i).trans ?_,fun i => (h.contract i).trans ?_⟩,
    h.even_nonneg,h.even_le,fun i => (h.parity i).trans ?_,fun i => (h.project i).trans ?_⟩
  all_goals
    have := h.nonneg i
    have := h.even_nonneg i
    gcongr

def Lower (A : D.Dynamics P ε) (g μ : ℝ) (r : ℕ) (f : Test) (α : ℝ) (v : R3) :=
  (∀ n m, Integrable (jetIntegrand A g μ r f α v n m) ∧
    Tendsto (fun q => -(jetDiff A g μ r f α v n m q)/2) atTop
      (𝓝 (infrared A g μ r f α v n m))) ∧
  (∃ J, Budget J (s P ε) (decay P ε) ∧
    Infrared J (s P ε) (decay P ε) P.L (infrared A g μ r f α v)) ∧
  SmallEnd (Function.swap (infrared A g μ r f α v))

theorem infrared_cost (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (ht : ∀ i, Terminal A g μ C i) (he : C*ε < 1) (hε : ε ≤ 1/5)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (hk : Budget K (s P ε) (decay P ε))
    (h : ∀ n, ∃ c b e, RootControl A g μ n r f K c b e)
    (α : ℝ) (v : R3) : Lower A g μ r f α v := by
  let J := max K (rootPrice D α v * irPrice A R M C f / 2)
  have hj : K ≤ J := le_max_left ..
  have hb := budget A (hk.K1.trans hj)
  have H : Infrared J (s P ε) (decay P ε) P.L (infrared A g μ r f α v) := by
    constructor
    intro n
    obtain ⟨c,b,e,hu⟩ := h n
    refine ⟨c,b,e,source_enlarge hk.pos.le hu.1 hj,hu.2.1.trans hj,fun m => ?_⟩
    have h1 := hu.1.nonneg m
    have h2 := hu.1.even_nonneg m
    have := hk.pos
    exact (hu.ir hs hc hg (ht _) he hf hr α v).2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
        (by positivity))
  have hp : Abstract.Range (P.L:ℝ) (scalingDimension ε) ε := ⟨P.L1,A.S.small.range.1,hε,rfl⟩
  refine ⟨fun n m => ?_,⟨J,hb,H⟩,H.small hb (zero_lt_one.trans P.L1) hp.ir⟩
  obtain ⟨_,_,_,hu⟩ := h n
  have hv := hu.ir (m := m) hs hc hg (ht _) he hf hr α v
  exact ⟨hv.1,hv.2.1⟩

theorem Input.infrared (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
      ∀ (f : Test), HasCompactSupport f → ∃ r, Encloses (blocks r) f ∧
        ∀ α v, Lower A g μ r f α v := by
  obtain ⟨C,_,ht⟩ := h.terminal
  have hu : ∀ᶠ e in 𝓝[>] (0:ℝ), C*e < 1 := eventually_nhdsWithin_of_eventually_nhds
    (((continuous_const.mul continuous_id : Continuous fun x : ℝ => C*x).tendsto 0).eventually_lt_const
      (by norm_num))
  filter_upwards [h.ir_norm hm hK hl hw hw',h.single,ht,hu,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/5)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with ε hn hs ht he hε
  intro A g μ hc hg f hf
  obtain ⟨R,M,hf⟩ := boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_ge (R+2)
  obtain ⟨J,hj,h⟩ := hn A R M hf.2.1 r hr
  exact ⟨r,encloses_blocks hr hf.1,infrared_cost hs hc hg (ht _ _ _ hc) he hε.le hf hr hj
    (fun n => h _ _ hc hg n _ hf)⟩

end
end ConformalPhi4.Limit
