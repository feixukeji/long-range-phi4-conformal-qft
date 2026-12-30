import ConformalPhi4.Limit.Density

/-! 固定空间窗内的 Ward 右端逐项去体积。所有局部观测量都用同一列高斯测度。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (v1 v2 NN BC)

def onePoint (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (F : ℝ → ℝ) (x : E3) :=
  localLimit γ W (fun φ => F ((φ : E3 → ℝ) x))

def twoPoint (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (g μ c : ℝ) (x y : E3) :=
  localLimit γ W (atPair (pairPoly g μ c) x y)

def localRhs (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (Δ g μ c p : ℝ)
    (s j : E3 → ℝ) (K : E3 → E3 → ℝ) :=
  (∫ x, s x * onePoint γ W (NN Δ g μ c) x) +
  Δ * (c-p) * (∫ x, s x * onePoint γ W (v2 g μ c) x) +
  1/2 * sourcePair j K -
    (∫ z : E3 × E3, j z.1 * K z.1 z.2 * onePoint γ W (v1 g μ c) z.2) +
    1/2 * (∫ z : E3 × E3, K z.1 z.2 * twoPoint γ W g μ c z.1 z.2)

variable {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ}
  {K : E3 → E3 → ℝ} {j s : E3 → ℝ} {g μ c : ℝ}

lemma cross_limit [∀ q, IsProbabilityMeasure (γ q)] (h : DegreeSix γ W)
    (hw : ∀ q, Measurable (W q)) (hj : Continuous j)
    (hK : Continuous (Function.uncurry K)) (hc : HasCompactSupport (Function.uncurry K))
    (g μ c : ℝ) :
    Tendsto (fun q => cross (γ q) (W q) g μ c 1 j K) atTop
      (𝓝 (∫ z : E3 × E3, j z.1 * K z.1 z.2 * onePoint γ W (v1 g μ c) z.2)) := by
  have hi : Integrable (fun z : E3 × E3 => j z.1 * K z.1 z.2) :=
    ((hj.comp continuous_fst).mul hK).integrable_of_hasCompactSupport hc.mul_left
  have hf : Continuous (Function.uncurry (fun x _ : ℝ => v1 g μ c x)) :=
    (Ward1.v1_cont g μ c).comp continuous_fst
  have hp := h.first g μ c
  refine (hp.spread hw hf measurable_snd measurable_snd hi).congr fun q => ?_
  refine (integral_prod _ (hp.integrable hw hf measurable_snd measurable_snd hi q)).trans ?_
  simp only [cross,Pi.one_apply,one_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x =>
    integral_congr_ae (ae_of_all _ fun y => ?_))
  exact mul_assoc ..

lemma pair_limit [∀ q, IsProbabilityMeasure (γ q)] (h : DegreeSix γ W)
    (hw : ∀ q, Measurable (W q)) (hp : ∀ q φ, 0 < W q φ) (hz : ∀ q, 0 < ∫ φ, W q φ ∂γ q)
    (hK : Continuous (Function.uncurry K)) (hc : HasCompactSupport (Function.uncurry K))
    (g μ c : ℝ) :
    Tendsto (fun q => avg (γ q) (W q) (pairV g μ c 1 K)) atTop
      (𝓝 (∫ z : E3 × E3, K z.1 z.2 * twoPoint γ W g μ c z.1 z.2)) := by
  have hi : Integrable (Function.uncurry K) := hK.integrable_of_hasCompactSupport hc
  have hu : PairLimit γ W (pairPoly g μ c) := h.pair g μ c
  exact (hu.spread hw (pair_cont ..) measurable_fst measurable_snd hi).congr fun q =>
    (pair_avg hu q (hw q) (hp q) (hz q) hK hc).symm

variable {D : DCutoff} {Δ : ℝ} {L n m : ℕ} {f : Test}

lemma weightAt_meas (D : DCutoff) (Δ g μ : ℝ) (hL : 1 ≤ L) (n m : ℕ)
    (hf : HasCompactSupport f) (q : ℕ) :
    Measurable (weightAt D Δ g μ L n m f q) :=
  ((D.measurable_V ..).neg.add (Ward1.Jf_meas
    (bareSource_BC (pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) n) Δ hf))).exp

set_option maxHeartbeats 600000 in
theorem local_rhs_limit (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian Δ L (n+m) q (γ q)) (hf : HasCompactSupport f)
    (h : DegreeSix γ (weightAt D Δ g μ L n m f)) (c p : ℝ) (hs : BC s)
    (hK : Continuous (Function.uncurry K)) (hc : HasCompactSupport (Function.uncurry K)) :
    let W := weightAt D Δ g μ L n m f
    let j := bareSource ((L:ℝ)^n) Δ f
    Tendsto (fun q => rhs (γ q) (W q) Δ g μ c p 1 s j K) atTop
      (𝓝 (localRhs γ W Δ g μ c p s j K)) := by
  intro W j
  have hp (q) := (law q).1
  have hw := weightAt_meas D Δ g μ hL n m hf
  have hz (q) : 0 < ∫ φ, W q φ ∂γ q :=
    integral_exp_pos (weight_int hL hg (law q) hf μ)
  have h₁ : Tendsto (fun q => avg (γ q) (W q) (transport Δ g μ c s)) atTop
      (𝓝 (∫ x, s x * onePoint γ W (NN Δ g μ c) x)) := by
    have ht := h.transport Δ g μ c
    have hu : Continuous (Function.uncurry (fun t _ : ℝ => NN Δ g μ c t)) :=
      (Ward1.NN_cont ..).comp continuous_fst
    refine (ht.spread hw hu measurable_id measurable_id hs.integrable).congr fun q => ?_
    obtain ⟨C,_,hC⟩ := gaussian_GF hL hd (law q)
    exact (avg_single (weight_um hL hg (law q) hC hf μ) (um_transport hC Δ g μ c) hs).symm
  have h₂ : Tendsto (fun q => avg (γ q) (W q) (diagonalV g μ c s)) atTop
      (𝓝 (∫ x, s x * onePoint γ W (v2 g μ c) x)) := by
    have ht := h.second g μ c
    have hu : Continuous (Function.uncurry (fun t _ : ℝ => v2 g μ c t)) :=
      (Ward1.v2_cont ..).comp continuous_fst
    refine (ht.spread hw hu measurable_id measurable_id hs.integrable).congr fun q => ?_
    obtain ⟨C,_,hC⟩ := gaussian_GF hL hd (law q)
    exact (avg_single (weight_um hL hg (law q) hC hf μ)
      (Ward1.um_v2 (g := g) (μ := μ) (c := c) hC) hs).symm
  have hj : Continuous j := sm_cont (bareTest _ _ _)
  have h₃ := cross_limit h hw hj hK hc g μ c
  have h₄ := pair_limit h hw (fun _ _ => Real.exp_pos _) hz hK hc g μ c
  exact (((h₁.add (h₂.const_mul (Δ*(c-p)))).add_const (1/2 * sourcePair j K)).sub h₃).add
    (h₄.const_mul (1/2))

end
end ConformalPhi4.Limit
