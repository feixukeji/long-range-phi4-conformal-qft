import ConformalPhi4.WardBlockBare

/-! Fixed-cell volume limits of the two pieces of the initial tangent. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open Ward1 (NN UM)
variable {Q : Measure Sm} [IsProbabilityMeasure Q] {w : Sm → ℝ}

lemma weighted_spatial {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {u : E → Sm → ℝ} (hf : Measurable (Function.uncurry u)) (hw : Measurable w)
    {K : E → ℝ} (hm : Measurable K) (hi : Integrable K μ)
    (hint : ∀ x, Integrable (fun φ => w φ * u x φ) Q)
    {b : ℝ} (hb : ∀ x, (∫ φ, ‖w φ * u x φ‖ ∂Q) ≤ b) :
    Integrable (fun φ => w φ * ∫ x, K x * u x φ ∂μ) Q ∧
    avg Q w (fun φ => ∫ x, K x * u x φ ∂μ) = ∫ x, K x * avg Q w (u x) ∂μ := by
  refine ⟨?_,avg_spatial hf hw hm hi hint hb⟩
  let H := fun x φ => K x * (w φ * u x φ)
  have hH : Measurable (Function.uncurry H) :=
    (hm.comp measurable_fst).mul ((hw.comp measurable_snd).mul hf)
  have h : Integrable (Function.uncurry H) (μ.prod Q) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (hint x).const_mul (K x)),?_⟩
    refine (hi.norm.mul_const b).mono' hH.aestronglyMeasurable.norm.integral_prod_right'
      (ae_of_all _ fun x => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [H,norm_mul (K x),integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  refine h.integral_prod_right.congr (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)

variable {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ} {Δ : ℝ} {L q : ℕ}

lemma cell_pair_avg [∀ q, IsProbabilityMeasure (γ q)]
    (h : PairLimit γ W (pairPoly g m C)) (q : ℕ) (hw : Measurable (W q))
    (hp : ∀ φ, 0 < W q φ) (hz : 0 < ∫ φ, W q φ ∂γ q)
    (D : DCutoff) (P : Plan N) (hy : y.lev = 0) :
    Integrable (fun φ => W q φ * cellPair D g m C y φ) (γ q) ∧
    avg (γ q) (W q) (cellPair D g m C y) = ∫ p, pairWeight D y p *
      sample γ W (atPair (pairPoly g m C) p.1 p.2) q := by
  let u := fun p : E3 × E3 => atPair (pairPoly g m C) p.1 p.2
  have hm : Measurable (Function.uncurry u) := (pair_cont g m C).measurable.comp
    ((joint_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (joint_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  obtain ⟨b,hb⟩ := h.2.1
  let a := b * ∫ φ, W q φ ∂γ q
  have hh (x y) : (∫ φ, W q φ * atPair (pairPoly g m C) x y φ ∂γ q) ≤ a :=
    (div_le_iff₀ hz).mp ((le_abs_self _).trans (hb q x y))
  refine weighted_spatial (u := u) hm hw (pairWeight_meas ..) (pairWeight_integrable P D hy)
    (fun p => h.1 q p.1 p.2) (b := a+a) ?_
  rintro ⟨x,z⟩
  refine (integral_mono ((h.1 q x z).norm) ((h.1 q x x).add (h.1 q z z)) ?_).trans ?_
  · intro φ
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (hp φ),Pi.add_apply,atPair,pairPoly,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp φ).le
    nlinarith [sq_nonneg (|Ward1.v1 g m C ((φ : E3 → ℝ) x)| - |Ward1.v1 g m C ((φ : E3 → ℝ) z)|),
      sq_abs (Ward1.v1 g m C ((φ : E3 → ℝ) x)),sq_abs (Ward1.v1 g m C ((φ : E3 → ℝ) z))]
  rw [integral_add' (h.1 q x x) (h.1 q z z)]
  exact add_le_add (hh x x) (hh z z)

lemma cell_local_avg (hw : Measurable w) (h : UM Q (fun φ x =>
    w φ * NN Δ g m C ((φ:E3 → ℝ) x))) (y : Blk) :
    Integrable (fun φ => w φ * cellNN Δ g m C y φ) Q ∧
    avg Q w (cellNN Δ g m C y) =
      ∫ x in cb y, avg Q w (fun φ => NN Δ g m C ((φ:E3 → ℝ) x)) := by
  let u := fun (x : E3) (φ : Sm) => NN Δ g m C ((φ:E3 → ℝ) x)
  have hu : Measurable (Function.uncurry u) :=
    (Ward1.NN_cont ..).measurable.comp (joint_meas.comp measurable_swap)
  have hn := h.of_le (h' := fun φ x => ‖w φ * u x φ‖) h.meas.norm (c := 1)
    (fun φ x => by simp [u,Real.norm_eq_abs])
  obtain ⟨b,hb⟩ := hn.bd_E
  have hh := weighted_spatial hu hw measurable_const
    (integrable_const (μ := volume.restrict (cb y)) (1:ℝ)) h.integrable
    (fun x => (le_abs_self _).trans (hb x))
  simpa only [cellNN,u,one_mul] using! hh

def cellLimit (D : DCutoff) (Δ g m c : ℝ) (y : Blk)
    (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) :=
  (∫ x in cb y, onePoint γ W (NN Δ g m c) x) +
    ∫ p, pairWeight D y p * twoPoint γ W g m c p.1 p.2

theorem cell_sample (P : Plan N) (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian Δ L (n+l) q (γ q)) (hf : HasCompactSupport f)
    (h : DegreeSix γ (weightAt D Δ g m L n l f)) (c : ℝ) (hy : y.lev = 0) :
    let W := weightAt D Δ g m L n l f
    let G := cellDefect D Δ g m c y
    (∀ q, Integrable (fun φ => W q φ * G φ) (γ q)) ∧
      Tendsto (sample γ W G) atTop (𝓝 (cellLimit D Δ g m c y γ W)) := by
  intro w G
  have hp (q) := (law q).1
  have hw := weightAt_meas D Δ g m hL n l hf
  have hs (q) : UM (γ q) (fun φ x => w q φ * NN Δ g m c ((φ:E3 → ℝ) x)) := by
    obtain ⟨_,_,hC⟩ := gaussian_GF hL hd (law q)
    exact (weight_um hL hg (law q) hC hf m).mul (um_transport hC Δ g m c)
  have hz (q) : 0 < ∫ φ, w q φ ∂γ q := integral_exp_pos (weight_int hL hg (law q) hf m)
  have hn q := cell_local_avg (hw q) (hs q) y
  have hq q := cell_pair_avg (h.pair g m c) q (hw q) (fun _ => Real.exp_pos _) (hz q) D P hy
  refine ⟨fun q => ?_,?_⟩
  · simp only [G,cellDefect,mul_add]
    exact (hn q).1.add (hq q).1
  have ht : Continuous (Function.uncurry (fun t _ : ℝ => NN Δ g m c t)) :=
    (Ward1.NN_cont ..).comp continuous_fst
  have h₁ := (h.transport Δ g m c).spread hw ht measurable_id measurable_id
    (integrable_const (μ := volume.restrict (cb y)) (1:ℝ))
  simp only [one_mul] at h₁
  have h₂ := (h.pair g m c).spread hw (pair_cont ..) measurable_fst measurable_snd
    (pairWeight_integrable P D hy)
  refine (h₁.add h₂).congr fun q => ?_
  have he : sample γ w G q = avg (γ q) (w q) (cellNN Δ g m c y) +
      avg (γ q) (w q) (cellPair D g m c y) := by
    simp only [sample,avg,G,cellDefect,mul_add]
    rw [integral_add (hn q).1 (hq q).1,add_div]
  rw [he,(hn q).2,(hq q).2]; rfl

end
end ConformalPhi4.Limit
