import ConformalPhi4.Limit.LastLinear

/-! 真实零源单位的喷射。用每个有限体积上两份相同的配分函数相除，
不将传播的单位直接等同于新一层的代表。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Jet Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B : Finset Blk}
  {k : Data A} {u : Sm} {n : ℕ} {w : Volume.Sequence} {γ : Measure Sm}

lemma series_value (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (hw : Fits A B w k)
    (hu : CompactPath u) :
    Tendsto (fun q => seriesPath A g μ n q w hu 0) atTop (𝓝 (Limit.terminal A g μ n k)) := by
  refine (hw.single_sum room.toTerminalRoom hc n).congr fun q => ?_
  rw [seriesPath,zero_smul]
  exact marked_ratio _ _ _

omit [NeZero P.L] in
lemma moved_pos (hg : 0 < g) {m q : ℕ} (law : D.Gaussian (scalingDimension ε) P.L (n+m) q γ)
    (A : D.Dynamics P ε) {f : Test} (hf : HasCompactSupport f) (k : Sm) (t : ℝ) :
    0 < moved γ (weightAt D (scalingDimension ε) g μ P.L n m f q) k t := by
  have := law.1
  obtain ⟨C,_,hC⟩ := gaussian_GF P.odd.pos (dim_lower A) law
  have hi := moved_integrable hC (front_bc A n hf) (cellWeight_bc (side_positive P.odd.pos (n+m) q))
    (cellWeight_nonneg _) hg μ (D.P (scalingDimension ε) 0 1 0) k t
  have he : Integrable (fun φ => weightAt D (scalingDimension ε) g μ P.L n m f q (φ+t • k)) γ := by
    simpa only [Gf_cell,weightAt,frontSource] using hi
  exact integral_exp_pos he

theorem seed_jet (room : MarkRoom A) (rt : JetRoom A) (he : P.A*ε ≤ P.cL)
    (hc : A.Critical g μ) (hg : 0 < g) (n i : ℕ) (z : E3) {j : Fin 3} (hj : j ≠ 0) :
    let u := rootDir D (euclid z)
    let k := seed A g μ n i
    SmoothLines A k u ∧ Summable (lastTerm A g μ (n+i) k u j) ∧
      lastRead A g μ (n+i) k u j = 0 := by
  intro u k
  have hh : Confined {origin 0} 0 := by intro x hx; exact (hx rfl).elim
  have hf : HasCompactSupport (0:Test) := HasCompactSupport.zero
  have hr : Encloses {origin 0} 0 := by simp [Encloses]
  have hs : IsShift D (scalingDimension ε) ((P.L:ℝ)^n) 0 0 := by intro x; simp
  let w := atSeed A g μ n {origin 0} hh.compact
  let v := lastSeries A g μ n 0 w i
  have ht := (unit_before room.toRoom hc n (center_poly P 0)).shift hh (center_poly P 0).2
  have hw : Fits A {origin 0} w (unitMark A g μ n {origin 0}) := by
    rw [move_zero] at ht
    exact ht
  have hv : Fits A (regionAt P.L {origin 0} i) v k :=
    fits_final room he hc n i hw (located_zero _)
  choose γ hγ using fun q => D.exists_gaussian (scalingDimension ε) P.odd.pos (n+i) q
  have hu : CompactPath u := rootDir_cs D z
  have hR := (dir_range (root_direction D (euclid z))).radius A
  obtain ⟨hs',_,hl⟩ := series_limit rt hc (n+i) hv hu hR j
  refine ⟨smooth_lines rt hv hu hR,hs',tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)⟩
  have h := shifted_factor room he hc hg hγ hf (center_poly P 0) hr hs hh hu
  filter_upwards [h] with q hq
  obtain ⟨c,hc'⟩ := hq
  have hz : ((0:Test) : R3 → ℝ) ∘ euclid = 0 := rfl
  have eq (t : ℝ) : 1 = c * seriesPath A g μ (n+i) q v hu t := by
    have hp := (moved_pos (μ := μ) hg (hγ q) A hf (shrink A (n+i) u) t).ne'
    have he' := hc' t
    rw [shiftRatio,div_self (Complex.ofReal_ne_zero.mpr hp),hz,source_zero] at he'
    simpa only [FluctuationLaw.smearSource,Pi.zero_apply,zero_mul,integral_zero,mul_zero,
      Complex.ofReal_zero,Complex.exp_zero,one_mul] using he'
  have hne : c ≠ 0 := left_ne_zero_of_mul ((eq 0).symm.trans_ne one_ne_zero)
  have hconst : seriesPath A g μ (n+i) q v hu = fun _ => seriesPath A g μ (n+i) q v hu 0 :=
    funext fun t => mul_left_cancel₀ hne ((eq t).symm.trans (eq 0))
  rw [hconst]
  fin_cases j
  · exact (hj rfl).elim
  · simp [component]
  simp [component]

end
end ConformalPhi4.Limit
