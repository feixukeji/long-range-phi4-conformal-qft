import ConformalPhi4.Limit.RankVariation

/-! 固定根的有限体积二阶变分差趋向 bareJet。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (v1 v2)
variable {D : DCutoff} {g μ Δ : ℝ} {L n m : ℕ} {f : Test}
  {γ : ℕ → Measure Sm} {k : Sm}

def secondLocal (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (j : E3 → ℝ) (g μ c : ℝ) (k : Sm) :=
  sourcePair j (tensor k) -
    2 * (∫ p : E3 × E3, j p.1 * tensor k p.1 p.2 * onePoint γ W (v1 g μ c) p.2) +
    (∫ p : E3 × E3, tensor k p.1 p.2 * twoPoint γ W g μ c p.1 p.2) -
    (∫ x, tensor k x x * onePoint γ W (v2 g μ c) x)

theorem second_limit (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian Δ L (n+m) q (γ q)) (hf : HasCompactSupport f)
    (h : DegreeSix γ (weightAt D Δ g μ L n m f)) (hk : Cs k) :
    let W := weightAt D Δ g μ L n m f
    let j := bareSource ((L:ℝ)^n) Δ f
    Tendsto (fun q => secondRatio (γ q) (W q) k) atTop
      (𝓝 (secondLocal γ W j g μ (D.P Δ 0 1 0) k)) := by
  intro W j
  let c := D.P Δ 0 1 0
  have hp (q) := (law q).1
  have hw := weightAt_meas D Δ g μ hL n m hf
  have hz (q) : 0 < ∫ φ, W q φ ∂γ q :=
    integral_exp_pos (weight_int hL hg (law q) hf μ)
  have hj : Continuous j := sm_cont (bareTest _ _ _)
  have h₁ := cross_limit h hw hj (tensor_cont k) (tensor_compact hk) g μ c
  have h₂ := pair_limit h hw (fun _ _ => Real.exp_pos _) hz (tensor_cont k) (tensor_compact hk) g μ c
  have hs : Ward1.BC (fun x => tensor k x x) :=
    (Ward1.BC.ofCont (sm_cont k) hk).mul (Ward1.BC.ofCont (sm_cont k) hk)
  have h₃ : Tendsto (fun q => avg (γ q) (W q) (diagonalV g μ c (fun x => tensor k x x))) atTop
      (𝓝 (∫ x, tensor k x x * onePoint γ W (v2 g μ c) x)) := by
    have ht := h.second g μ c
    have hu : Continuous (Function.uncurry (fun t _ : ℝ => v2 g μ c t)) :=
      (Ward1.v2_cont ..).comp continuous_fst
    refine (ht.spread hw hu measurable_id measurable_id hs.integrable).congr fun q => ?_
    obtain ⟨C,_,hC⟩ := gaussian_GF hL hd (law q)
    exact (avg_single (weight_um hL hg (law q) hC hf μ)
      (Ward1.um_v2 (g := g) (μ := μ) (c := c) hC) hs).symm
  refine ((((h₁.const_mul 2).const_sub (sourcePair j (tensor k))).add h₂).sub h₃).congr' ?_
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:E3)
  obtain ⟨q,hq⟩ := exists_nat_gt (2*R)
  filter_upwards [eventually_ge_atTop q] with i hi
  have hχ (x) (hx : (k : E3 → ℝ) x ≠ 0) : cellWeight (side L (n+m) i) x = 1 := by
    have hx' := Metric.mem_closedBall.mp (hR (subset_tsupport _ hx))
    rw [dist_zero_right] at hx'
    have hu : (i:ℝ)+3 ≤ side L (n+m) i :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hL))
    apply cell_small
    linarith [show (q:ℝ) ≤ i by exact_mod_cast hi]
  obtain ⟨C,_,hC⟩ := gaussian_GF hL hd (law i)
  have e := rank_variation hC (bareSource_BC
    (pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) n) Δ hf)
    (cellWeight_bc (side_positive hL (n+m) i)) (cellWeight_nonneg _) hg μ c hk hχ
  have hG : Ward1.Gf j (cellWeight (side L (n+m) i)) g μ c = W i := funext (Gf_cell D Δ g μ _ j)
  rw [hG] at e
  exact e.symm

variable {W W₀ : ℕ → Sm → ℝ} {c s Λ : ℝ}

lemma second_sub [∀ q, IsProbabilityMeasure (γ q)]
    (h : DegreeSix γ W) (h₀ : DegreeSix γ W₀)
    (hw : ∀ q, Measurable (W q)) (hw₀ : ∀ q, Measurable (W₀ q)) (g μ c Δ Λ : ℝ)
    (hs : 0 < s) (z : E3) (f : Test) :
    let k := bareRoot D Δ s z
    secondLocal γ W (bareSource Λ Δ f) g μ c k - secondLocal γ W₀ 0 g μ c k =
      bareJet D Δ Λ s f (fields γ W W₀ Δ g μ c) z := by
  intro k
  have hk : Cs k := bareRoot_cs D Δ hs z
  have hi : Integrable (Function.uncurry (tensor k)) :=
    (tensor_cont k).integrable_of_hasCompactSupport (tensor_compact hk)
  have ht : Integrable (fun x => tensor k x x) :=
    ((sm_cont k).mul (sm_cont k)).integrable_of_hasCompactSupport hk.mul_left
  have hv := (onePoint_field hw (Ward1.v2_cont g μ c) (h.second ..)).integrable ht
  have hv' := (onePoint_field hw₀ (Ward1.v2_cont g μ c) (h₀.second ..)).integrable ht
  have hq := (twoPoint_field hw h g μ c).integrable hi
  have hq' := (twoPoint_field hw₀ h₀ g μ c).integrable hi
  have hV : LocallyBoundedField (onePoint γ W (v1 g μ c)) :=
    onePoint_field hw (Ward1.v1_cont g μ c) (h.first ..)
  have hj : Continuous (bareSource Λ Δ f) := sm_cont (bareTest Λ Δ f)
  have hp := combine_source hj (tensor_cont k) (tensor_compact hk) hV
  have he := integral_sub hq hq'
  have hd := integral_sub hv hv'
  have hz : sourcePair 0 (tensor k) = 0 := by simp [sourcePair]
  simp only [Function.uncurry,tensor] at he hd
  have e : rootSpread D Δ s Prod.fst Prod.snd (sourceField (bareSource Λ Δ f)
      (onePoint γ W (v1 g μ c))) z = sourceTerm (bareSource Λ Δ f) (onePoint γ W (v1 g μ c))
      (tensor k) := integral_congr_ae (ae_of_all _ (fun p => (mul_assoc ..).symm))
  rw [bareJet]
  simp only [fields,e,← hp,secondLocal,Pi.zero_apply,hz,zero_mul,mul_zero,integral_zero]
  change _ = (∫ p : E3 × E3, (k:E3 → ℝ) p.1 * (k:E3 → ℝ) p.2 * (_ - _)) + _ -
    ∫ x, (k:E3 → ℝ) x * (k:E3 → ℝ) x * (_ - _)
  simp only [mul_sub,he,hd,tensor]
  ring

end
end ConformalPhi4.Limit
