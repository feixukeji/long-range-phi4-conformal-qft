import ConformalPhi4.Limit.RatioCalculus

/-! 有限体积二阶导数比值的两种求极限方式。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Jet Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {B : Finset Blk} {f : Test} {u : Sm}
  {n m r : ℕ} {γ : ℕ → Measure Sm}

lemma bare_limit (_hc : A.Critical g μ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+m) q (γ q))
    (hf : HasCompactSupport f) (h : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L n m f))
    (h₀ : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L n m 0)) (z : E3) :
    let W := weightAt D (scalingDimension ε) g μ P.L n m
    let k := shrink A (n+m) (rootDir D (euclid z))
    let v := actual D (scalingDimension ε) g μ P.L n m γ f
    Tendsto (fun q => ((secondRatio (γ q) (W f q) k - secondRatio (γ q) (W 0 q) k : ℝ) : ℂ))
      atTop (𝓝 (bareJet D (scalingDimension ε) ((P.L:ℝ)^n) (lowerScale P.L n m) f v z : ℂ)) := by
  intro W k v
  have hγ (q) := (law q).1
  have hk : Cs k := by
    unfold k; rw [shrink_root]; exact bareRoot_cs _ _ (lowerScale_pos P.odd.pos n m) _
  have hu := second_limit P.odd.pos (dim_lower A) hg law hf h hk
  have hv := second_limit P.odd.pos (dim_lower A) hg law (f := 0) HasCompactSupport.zero h₀ hk
  simp only [bare_empty] at hv
  have he := second_sub (D := D) h h₀ (weightAt_meas _ _ _ _ P.odd.pos n m hf)
    (weightAt_meas _ _ _ _ P.odd.pos n m (f := 0) HasCompactSupport.zero)
    g μ (D.P (scalingDimension ε) 0 1 0) (scalingDimension ε) ((P.L:ℝ)^n)
    (lowerScale_pos P.odd.pos n m) z f
  dsimp only at he
  rw [← shrink_root A] at he
  have ht := hu.sub hv
  change Tendsto _ _ (𝓝 (_ - _)) at ht
  rw [he] at ht
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht

lemma quotient_re {a b c : ℂ} (ha : a.im = 0) (x : ℝ) :
    (jetQuotient x a b c).re = x^2 + (2*x*b.re+c.re)/a.re := by
  have e : (a.re : ℂ) = a := Complex.ext rfl (by simp [ha])
  unfold jetQuotient
  conv_lhs => arg 1; rhs; rhs; rw [← e]
  simp [Complex.div_ofReal_re,← Complex.ofReal_pow]

variable [NeZero P.L]

set_option maxHeartbeats 700000 in
theorem jet_identity (room : MarkRoom A) (rt : JetRoom A) (he : P.A*ε ≤ P.cL)
    (hc : A.Critical g μ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+m) q (γ q))
    (hf : HasCompactSupport f) (hr : Encloses (blocks r) f)
    (h : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L n m f))
    (h₀ : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L n m 0))
    (hn : Limit.terminal A g μ (n+m) (Limit.run A g μ n (blocks r) f (offset A n f) m) ≠ 0)
    (z : E3) :
    let k := Limit.run A g μ n (blocks r) f (offset A n f) m
    let u := rootDir D (euclid z)
    let v := actual D (scalingDimension ε) g μ P.L n m γ f
    SmoothLines A k u ∧ (∀ j, Summable (lastTerm A g μ (n+m) k u j)) ∧
    (bareJet D (scalingDimension ε) ((P.L:ℝ)^n) (lowerScale P.L n m) f v z : ℂ) =
      jetQuotient (rootSource D P.L (scalingDimension ε) f m z) (Limit.terminal A g μ (n+m) k)
        (lastRead A g μ (n+m) k u 1) (lastRead A g μ (n+m) k u 2) := by
  intro k u v
  have hb := blocks_poly P.odd.pos r
  have hu : CompactPath u := rootDir_cs D z
  have hR : ∀ l, C2 l u ≤ A.S.rg.t := (dir_range (root_direction D (euclid z))).radius A
  have hs : IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f (offset A n f) :=
    H_shift D (dim_lower A) P.L1.le n f
  have hh := confined_shift A hr hs
  let w := atSeed A g μ n (blocks r) hh.compact
  let j := f ∘ euclid
  let y := lastSeries A g μ n j w m
  have hw : Fits A (regionAt P.L (blocks r) m) y k :=
    fits_final room he hc n m ((unit_before room.toRoom hc n hb).shift hh hb.2) (hr.located hf)
  have hlim := series_limit rt hc (n+m) hw hu hR
  refine ⟨smooth_lines rt hw hu hR,fun i => (hlim i).1,?_⟩
  let x := rootSource D P.L (scalingDimension ε) f m z
  let S := fun q => seriesPath A g μ (n+m) q y hu
  have ht : Tendsto (fun q => jetQuotient x (S q 0) (deriv (S q) 0) (deriv (deriv (S q)) 0))
      atTop (𝓝 (jetQuotient x (Limit.terminal A g μ (n+m) k)
      (lastRead A g μ (n+m) k u 1) (lastRead A g μ (n+m) k u 2))) :=
    ((((hlim 1).2.2.const_mul (2*(x:ℂ))).add (hlim 2).2.2).div
      (series_value rt hc (n+m) hw hu) hn).const_add ((x:ℂ)^2)
  refine tendsto_nhds_unique (bare_limit hc hg law hf h h₀ z) (ht.congr' ?_)
  filter_upwards [shifted_factor room he hc hg law hf hb hr hs hh hu,(hlim 1).2.1] with q hq hd
  obtain ⟨a,ha⟩ := hq
  have hk : Cs (shrink A (n+m) u) := by
    unfold u; rw [shrink_root]; exact bareRoot_cs _ _ (lowerScale_pos P.odd.pos n m) _
  exact (ratio_factor (x := x) (a := a) P.odd.pos (dim_lower A) hg (law q) hf hk hd ha).symm

end
end ConformalPhi4.Limit
