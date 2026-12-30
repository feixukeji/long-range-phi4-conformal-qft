import ConformalPhi4.Limit.Wrapped

/-! 固定方向的一元配分函数比。等式对整条实直线成立，
且前因子不依赖直线参数。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open BMS.FluctuationLaw (smearSource)
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {B : Finset Blk}
  {f : Test} {u H : Sm} {n m : ℕ} {γ : ℕ → Measure Sm}

lemma shrink_agree (A : D.Dynamics P ε) (M : ℕ) (hu : CompactPath u) :
    ∀ᶠ q in atTop, ∀ (x : E3), ‖x‖ ≤ side P.L M q / 2 → ∀ t : ℝ,
      (shrink A M (t • liftedDir hu q) : E3 → ℝ) x =
        t * (shrink A M u : E3 → ℝ) x := by
  filter_upwards [wrap_central hu] with q hq
  intro x hx t
  have hl := scale_pos A M
  have ha : ‖((P.L:ℝ)^M)⁻¹ • x‖ < ((q+3:ℕ):ℝ)/2+1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,inv_mul_lt_iff₀ hl]
    rw [DCutoff.side] at hx; push_cast; nlinarith
  simp only [shrink,scl_apply]
  change _ * (t * (liftedDir hu q : E3 → ℝ) _) = _
  rw [hq _ ha,mul_left_comm]

lemma shifted_moved (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (γ : ℕ → Measure Sm)
    (hf : HasCompactSupport f) (hu : CompactPath u) :
    ∀ᶠ q in atTop, ∀ t : ℝ,
      shiftedIntegral A g μ n m q (γ q) f (t • liftedDir hu q) =
        moved (γ q) (weightAt D (scalingDimension ε) g μ P.L n m f q) (shrink A (n+m) u) t := by
  obtain ⟨R,hR⟩ := (front_bc A n hf).supp
  obtain ⟨r,hr⟩ := exists_nat_gt (2*R)
  filter_upwards [shrink_agree A (n+m) hu,eventually_ge_atTop r] with q hq hqr
  intro t
  let p := side P.L (n+m) q
  let a := shrink A (n+m) (t • liftedDir hu q)
  let k := shrink A (n+m) u
  have hp : R ≤ p/2 := by
    have ht : (q:ℝ)+3 ≤ p := le_mul_of_one_le_right (by positivity) (one_le_pow₀ P.L1.le)
    linarith [show (r:ℝ) ≤ q by exact_mod_cast hqr]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have hv (x) (hx : ‖x‖ ≤ p/2) : ((a+ζ:Sm):E3 → ℝ) x = ((ζ+t • k:Sm):E3 → ℝ) x :=
    (congrArg (· + (ζ:E3 → ℝ) x) (hq x hx t)).trans (add_comm ..)
  have hV : D.V (scalingDimension ε) g μ p (a+ζ) = D.V (scalingDimension ε) g μ p (ζ+t • k) := by
    refine setIntegral_congr_fun (cell_meas p) fun y hy => ?_
    have he : eval (a+ζ) y = eval (ζ+t • k) y := hv y.ofLp (cell_large (by
      rw [cellWeight,if_pos (show euclid y.ofLp ∈ cell p from hy)]; exact one_ne_zero))
    simp only [he]
  have hj : smearSource (frontSource A n f) (a+ζ) = smearSource (frontSource A n f) (ζ+t • k) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rcases le_or_gt ‖x‖ R with hx|hx
    · rw [hv _ (hx.trans hp)]
    rw [hR x hx,zero_mul,zero_mul]
  exact congrArg Real.exp (congrArg₂ (· + ·) (congrArg Neg.neg hV) hj)

lemma rootDir_cs (D : DCutoff) (z : E3) : CompactPath (rootDir D (euclid z)) := by
  refine HasCompactSupport.intro (isCompact_closedBall z (1/2)) fun x hx => ?_
  exact by_contra fun hn => hx (Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]; exact rootDir_support D hn))

lemma shrink_root (A : D.Dynamics P ε) (n m : ℕ) (z : E3) :
    shrink A (n+m) (rootDir D (euclid z)) =
      bareRoot D (scalingDimension ε) (lowerScale P.L n m) z := by
  rw [shrink,bareRoot,lowerScale,Real.inv_rpow (scale_pos A _).le,Real.rpow_neg (scale_pos A _).le]

def seriesPath (A : D.Dynamics P ε) [NeZero P.L] (g μ : ℝ) (n q : ℕ)
    (w : Volume.Sequence) (hu : CompactPath u) (t : ℝ) :=
  atRatio A g μ q n (w (q+3)) (t • liftedDir hu q)

def shiftRatio (γ : Measure Sm) (W W₀ : Sm → ℝ) (k : Sm) (t : ℝ) :=
  (moved γ W k t : ℂ) / (moved γ W₀ k t : ℂ)

variable [NeZero P.L]

set_option maxHeartbeats 650000 in
theorem shifted_factor (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g μ)
    (hg : 0 < g) (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+m) q (γ q))
    (hf : HasCompactSupport f) (hb : IsPoly P.L 0 B) (hr : Encloses B f)
    (hs : IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (hh : Confined B H) (hu : CompactPath u) :
    let W := weightAt D (scalingDimension ε) g μ P.L n m
    let j := f ∘ euclid
    let w := lastSeries A g μ n j (atSeed A g μ n B hh.compact) m
    let x := smearSource (sourceAt P.L (scalingDimension ε) j m) u
    ∀ᶠ q in atTop, ∃ c : ℂ, ∀ t : ℝ,
      shiftRatio (γ q) (W f q) (W 0 q) (shrink A (n+m) u) t =
        c * (Complex.exp ((t*x:ℝ):ℂ) * seriesPath A g μ (n+m) q w hu t) := by
  intro W j w x
  have hj := hr.located hf
  have hf' := (unit_before room.toRoom hc n hb).shift hh hb.2
  filter_upwards [eventually_ge_atTop 26,hf'.eventually_side m,shifted_moved A g μ n m γ hf hu,
    shifted_moved A g μ n m γ (f := 0) HasCompactSupport.zero hu,
    wrap_source hu (hj.iterate P.odd (scalingDimension ε) m).1] with q hq hw h₁ h₂ h₃
  obtain ⟨ν,hν⟩ := D.exists_gaussian (scalingDimension ε) P.odd.pos n (sideAt P.L q m-3)
  refine ⟨frontGain A n f ν * gainAll A q m j,fun t => ?_⟩
  have hp : t • liftedDir hu q ∈ periodicSet ((q+3:ℕ):ℝ) :=
    fun x z => congrArg (t * ·) (wrap_periodic hu x z)
  have h₄ := shifted_band room he hc hg (by omega) (law q) hν hf hs hh hp
  have h₅ := marked_ratio_at (w := atSeed A g μ n B hh.compact) room he hc (by omega) hp
    n m hb hj hw.1 hw.2
  dsimp only at h₄
  rw [h₁,h₂,h₅,h₃] at h₄
  rw [mul_assoc]
  exact h₄

end
end ConformalPhi4.Limit
