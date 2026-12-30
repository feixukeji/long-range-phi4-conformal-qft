import ConformalPhi4.UV.Marked.ShiftLimit
import Mathlib.Order.Filter.Curry

/-! 剥去高斯因子后的精确命题。只比较零末场的相互作用部分。
n 是放大层，m 是内部胞腔的后续层数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {ν : UV.Law}
  {J : O.S.rg.Shell} {r : ℕ} {f : Test} {t : ℝ → ℝ}

abbrev depths : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

lemma depths_le : depths ≤ atTop := by
  rw [← prod_atTop_atTop_eq]
  exact curry_le_prod

lemma depths_fst : Tendsto Prod.fst depths atTop :=
  tendsto_fst.mono_left curry_le_prod

lemma scalar_depths (H : Ready W w e) (O : Orbit P e) (hf : HasCompactSupport f) (b : ℝ) :
    Tendsto (fun n => bareLimit H O n f) atTop (𝓝 b) ↔
      Tendsto (fun p : ℕ × ℕ => value H O p.1 (p.1+p.2) f) depths (𝓝 b) := by
  have hu (n : ℕ) : Tendsto (fun m => value H O n (n+m) f) atTop (𝓝 (bareLimit H O n f)) :=
    (value_limit H O n hf).comp (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)
  simp only [Metric.tendsto_nhds,depths,eventually_curry_iff]
  constructor
  · intro h δ hd
    filter_upwards [h (δ/2) (half_pos hd)] with n hn
    filter_upwards [Metric.tendsto_nhds.mp (hu n) _ (half_pos hd)] with m hm
    exact (dist_triangle ..).trans_lt ((add_lt_add hm hn).trans_eq (add_halves _))
  intro h δ hd
  filter_upwards [h (δ/2) (half_pos hd)] with n hn
  exact (le_of_tendsto ((hu n).dist tendsto_const_nhds) (hn.mono fun _ h => h.le)).trans_lt
    (half_lt_self hd)

lemma single_eventually (hp : ComparisonPlan P) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ D : DCutoff, SingleFormula D P e := by
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), P.A*e ≤ P.cL := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with e he
    rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  filter_upwards [Volume.markRoom_uniform hp.medium hp.high,Volume.terminal_uniform hp.medium,ht]
    with ε hm ht he D
  exact Volume.single_formula (hm D) (ht D) he

lemma TorusLimit.laplace (h : TorusLimit D P.L e g μ ν) (hs : SingleFormula D P e)
    (hc : A.Critical g μ) (hg : 0 < g) (hf : HasCompactSupport f) (hr : Encloses (blocks r) f) :
    Tendsto (fun n => Limit.laplace A g μ n n r f) atTop (𝓝 (Abstract.lap ν f)) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [h f hf _ (half_pos hd)] with n hn
  choose u hu using fun q => D.exists_cut (scalingDimension e) P.odd.pos hg μ n n q
  have hl := fixed_laplace hs hc hg n n hf hr hu
  change Tendsto (fun q => Abstract.lap (u q) f) atTop (𝓝 _) at hl
  apply lt_of_le_of_lt _ (half_lt_self hd)
  apply le_of_tendsto (hl.dist tendsto_const_nhds)
  filter_upwards [hn] with q hq
  rw [Real.dist_eq]
  exact (hq _ (hu q)).le

lemma common_gains (H : Ready W w e) (hj : ReferenceShell O D J)
    (hd : O.S.D.g = D.bump) (hf : HasCompactSupport f) :
    ∃ b > (0:ℝ),
      Tendsto (fun n => Real.exp (Limit.variance D (scalingDimension e) P.L n n f / 2))
        atTop (𝓝 b) ∧
      Tendsto (fun p : ℕ × ℕ => Real.exp (varianceAt H O p.1 (p.1+p.2) f / 2))
        depths (𝓝 b) := by
  obtain ⟨z,h₁,h₂⟩ := joint_variance H hj hd hf
  have hdiag : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
  exact ⟨_,Real.exp_pos _,((h₁.comp hdiag).div_const 2).rexp,
    ((h₂.mono_left depths_le).div_const 2).rexp⟩

lemma scalar_iff_gap (H : Ready W w e) (hj : ReferenceShell O D J)
    (hd : O.S.D.g = D.bump) (ht : TorusLimit D P.L e g μ ν) (hs : SingleFormula D P e)
    (hc : A.Critical g μ) (hg : 0 < g) (hf : HasCompactSupport f) (hr : Encloses (blocks r) f) :
    Tendsto (fun n => bareLimit H O n f) atTop (𝓝 (Abstract.lap ν f)) ↔
    Tendsto (fun p : ℕ × ℕ => gasRatio H O p.1 (p.1+p.2) f -
      bracket A g μ p.1 r f p.1) depths (𝓝 0) := by
  obtain ⟨b,hb,hd',hu⟩ := common_gains H hj hd hf
  have hv : Tendsto (fun n => bracket A g μ n r f n) atTop (𝓝 (Abstract.lap ν f / b)) := by
    refine ((ht.laplace hs hc hg hf hr).div hd' hb.ne').congr fun n => ?_
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  have hz : ∀ᶠ p : ℕ × ℕ in depths, value H O p.1 (p.1+p.2) f =
      Real.exp (varianceAt H O p.1 (p.1+p.2) f / 2) * gasRatio H O p.1 (p.1+p.2) f := by
    refine eventually_curry_iff.mpr (Eventually.of_forall fun n => ?_)
    exact (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id).eventually
      (terminal H O n hf)
  rw [scalar_depths H O hf]
  constructor
  · intro h
    have h₁ := (h.div hu hb.ne').sub (hv.comp depths_fst)
    rw [sub_self] at h₁
    refine h₁.congr' ?_
    filter_upwards [hz] with p hp
    dsimp only [Function.comp_apply,Pi.div_apply]
    rw [hp,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  intro h
  have h₁ := hu.mul (h.add (hv.comp depths_fst))
  rw [zero_add,mul_div_cancel₀ _ hb.ne'] at h₁
  refine h₁.congr' ?_
  filter_upwards [hz] with p hp
  dsimp only [Function.comp_apply]
  rw [sub_add_cancel,hp]

def GasComparison (H : Ready W w e) (O : Orbit P e) (A : D.Dynamics P e) (g μ : ℝ) :=
  ∀ f : Test, HasCompactSupport f → ∃ r, Encloses (blocks r) f ∧
    Tendsto (fun p : ℕ × ℕ => gasRatio H O p.1 (p.1+p.2) f - bracket A g μ p.1 r f p.1)
      depths (𝓝 0)

theorem gas_iff_compare (hj : ReferenceShell O D J) (hd : O.S.D.g = D.bump)
    (ht : TorusLimit D P.L e g μ ν) (hs : SingleFormula D P e)
    (hc : A.Critical g μ) (hg : 0 < g) :
    GasComparison H O A g μ ↔ Compare H O D g μ := by
  rw [ht.iff hg]
  constructor
  · intro h f hf
    obtain ⟨r,hr,hh⟩ := h _ hf
    exact (scalar_iff_gap H hj hd ht hs hc hg hf hr).mpr hh
  intro h f hf
  obtain ⟨r,_,hr⟩ := common_region P.odd.pos hf.isCompact
  have hu := hr f (Set.Subset.refl _)
  exact ⟨r,hu,(scalar_iff_gap H hj hd ht hs hc hg hf hu).mp (h _ hf)⟩

def Interaction (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {W : Thresholds P} {w : Weights} (H : Ready W w ε)
    (O : Orbit P ε), O.S.D.g = t ε • D.bump → 0 < O.g → O.Ten →
    ∀ (ht : 0 < t ε) (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
      let g := (bump D (t ε) ht).center P.L ε
      B.Critical g m → Tracks O B g m → GasComparison H O B g m

theorem interaction_iff_real (H₉ : BMSEstimatesOrder 9) (hs : Shape D t) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P →
      (Interaction D t P ↔ RealEstimates D t P) := by
  filter_upwards [reference_torus (N := N) H₉ hs,comparison_iff_real (N := N) H₉ hs]
    with L hl hcompare P hP hp
  rw [← hcompare P hP hp]
  have h := (hl P hP hp).and (single_eventually hp)
  constructor
  · intro hi
    filter_upwards [hi,h] with ε hε hh
    intro W w H O hd hg hT ha B m g hc htr
    obtain ⟨ν,hν⟩ := hh.1 ha B m hc
    have hI := hε H O hd hg hT ha B m hc htr
    obtain ⟨he,_⟩ := htr
    exact (gas_iff_compare (reference_reindex ha hd B he) hd hν (hh.2 _) hc B.S.pos).mp hI
  intro hi
  filter_upwards [hi,h] with ε hε hh
  intro W w H O hd hg hT ha B m g hc htr
  obtain ⟨ν,hν⟩ := hh.1 ha B m hc
  have hI := hε H O hd hg hT ha B m hc htr
  obtain ⟨he,_⟩ := htr
  exact (gas_iff_compare (reference_reindex ha hd B he) hd hν (hh.2 _) hc B.S.pos).mpr hI

end
end ConformalPhi4.Flow.FC.UV.Marked
