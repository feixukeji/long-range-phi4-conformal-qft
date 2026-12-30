import ConformalPhi4.Limit.ClusterCost

/-! 局部多项式的远处响应。把物理检验函数换成裸源后，用 n=0 的两条对接式；
故最初的一步就可直接使用 κ 下的 merge。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ H C R T U c d K : ℝ} {A : D.Dynamics P ε} {X : Finset Blk}
  {γ : ℕ → Measure Sm} {M r j k : ℕ} {f : Test}

def barePrice (D : DCutoff) (Δ : ℝ) (L M : ℕ) (f : Test) :=
  gaussPrice D Δ L M f + gaussPrice D Δ L M 0

def responsePrice (A : D.Dynamics P ε) (H C R c K U : ℝ) (r M : ℕ) (f : Test) :=
  barePrice D (scalingDimension ε) P.L M f *
    pairPrice (H*R+C) c K (unitCost P.L (blocks r) (bulkCost A)) U M

set_option maxHeartbeats 600000 in
theorem far_read (h : SingleFormula D P ε) (h' : InsertionFormula D P ε)
    (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (src : SourceEstimate D P ε R H) (sh : ShiftEstimate D P ε C)
    (hm : MergeEstimate D P ε 0 R c) (hc : A.Critical g μ) (hg : 0 < g)
    (ht : Terminal A g μ K M) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc' : 0 ≤ c)
    (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (0+M) q (γ q))
    (hf : HasCompactSupport f) (hr : Encloses (blocks r) f) (hR : mass (f ∘ euclid) ≤ R)
    {l : Blk} {v : Family A} (hv : Volume.Input A P.κ {l} v)
    (hX : ∀ Y, Y ≠ X → ∀ φ, values v Y φ = 0)
    (hU : 0 ≤ U) (hb : large A 0 0 P.κ (values v) ≤ ENNReal.ofReal U)
    {F : Sm → ℝ} (hobs : ∀ φ, observable A g μ X (values v) φ = (F φ : ℂ))
    (hi : ∀ q, Integrable (fun φ => weightAt D (scalingDimension ε) g μ P.L 0 M f q φ *
      F φ) (γ q))
    (hap : Apart (Tch P.L) X (blocks r)) (hd : 1 ≤ d)
    (hgap : BlockGap (blocks r) {l} ((3*P.L:ℝ)^M*d)) :
    |localLimit γ (weightAt D (scalingDimension ε) g μ P.L 0 M f) F -
      (terminal A g μ M (propagate A g μ 0 0 (values v) M)).re| ≤
      gaussPrice D (scalingDimension ε) P.L M f *
        (pairPrice (H*R+C) c K (unitCost P.L (blocks r) (bulkCost A)) U M * 2^(-d/2)) := by
  have hv' : Ready A {l} (values v) U := ⟨hU,hv.1,hv.2.1,hb⟩
  obtain ⟨hw,hb'⟩ := unit_bound hc he 0 (blocks_poly P.odd.pos r)
  have hu : Ready A (blocks r) (unitMark A g μ 0 (blocks r)) (unitCost P.L (blocks r) (bulkCost A)) :=
    ⟨by unfold unitCost; positivity,blocks_poly P.odd.pos _,hw,hb'⟩
  have hj := hr.located hf
  have hi' := inserted_limit h h' hc hg law hf hr hv
    (fun Y hn => hX Y (fun hh => hn hh.le)) hobs hi
  choose u hcut using fun q => D.exists_cut (scalingDimension ε) P.odd.pos hg μ 0 M q
  have hz := vol_jensen P.odd.pos hg hcut hf (fixed_laplace h hc hg 0 M hf hr hcut)
  rw [zero_laplace] at hz
  rw [localLimit,hi'.limUnder_eq,zero_inserted A g μ r M f hap hX,zero_laplace]
  exact ratio_bound (Real.exp_pos _) hz (real_terminal hc ht
    (hu.run hs src sh hc hj hR hH hC 0 M).atMark
    (real_propagate hc 0 _ (real_unit hc 0 _) M))
    (both_error hs src sh hm hc ht hH hC hc' hu hv' hj hR hd hgap)

set_option maxHeartbeats 650000 in
theorem far_powers (h : SingleFormula D P ε) (h' : InsertionFormula D P ε)
    (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (src : SourceEstimate D P ε R H) (sh : ShiftEstimate D P ε C)
    (hm : MergeEstimate D P ε 0 R c) (hc : A.Critical g μ) (hg : 0 < g)
    (ht : Terminal A g μ K M) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc' : 0 ≤ c)
    (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (0+M) q (γ q))
    (hf : HasCompactSupport f) (hr : Encloses (blocks r) f) (hR : mass (f ∘ euclid) ≤ R)
    (hx : IsPoly P.L 0 X) (u v : X) {x y : E3} (hx' : x ∈ cube u.val.pos)
    (hy' : y ∈ cube v.val.pos) (hj : j+k ≤ 9)
    (hU : 0 ≤ U) (hb : polymerWeight P.L 0 X * ENNReal.ofReal (monoCost A X (j+k)) ≤ ENNReal.ofReal U)
    (hap : Apart (Tch P.L) X (blocks r)) (hd : 1 ≤ d)
    (hgap : BlockGap (blocks r) {u.val} ((3*P.L:ℝ)^M*d)) :
    |localLimit γ (weightAt D (scalingDimension ε) g μ P.L 0 M f) (powers j k x y) -
     localLimit γ (weightAt D (scalingDimension ε) g μ P.L 0 M 0) (powers j k x y)| ≤
      responsePrice A H C R c K U r M f * (2:ℝ)^(-d/2) := by
  obtain ⟨w,hw,hw',hb',ho⟩ := powers_mark hc he hs hx u v hx' hy' hj
  have hR' : mass (((0:Test) : R3 → ℝ) ∘ euclid) ≤ R := by
    have := (integral_nonneg (fun _ => abs_nonneg _)).trans hR
    simpa [mass,Function.comp_def] using this
  have h₀ := far_read h h' he hs src sh hm hc hg ht hH hC hc' law (f := 0)
    HasCompactSupport.zero (by simp [Encloses]) hR' (hw _ u.property) hw' hU (hb'.trans hb) ho
    (fun q => powers_int (f := 0) P.odd.pos (dim_lower A) hg (law q) HasCompactSupport.zero μ j k x y)
    hap hd hgap
  have h₁ := far_read h h' he hs src sh hm hc hg ht hH hC hc' law hf hr hR (hw _ u.property)
    hw' hU (hb'.trans hb) ho (fun q => powers_int P.odd.pos (dim_lower A) hg (law q) hf μ j k x y)
    hap hd hgap
  rw [abs_sub_comm] at h₀
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₀).trans_eq (by unfold responsePrice barePrice; ring))

end
end ConformalPhi4.Limit
