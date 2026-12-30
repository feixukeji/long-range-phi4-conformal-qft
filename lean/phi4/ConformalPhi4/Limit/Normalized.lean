import ConformalPhi4.Limit.BareInsert

/-! 带源的固定局部观测量。分子按甲的约定除以无源配分函数，
再除以实际 Laplace 变换，得到 E_f。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {ε g μ Δ : ℝ} {A : D.Dynamics P ε} {f : Test} {L n m q : ℕ}
  {γ : ℕ → Measure Sm} {X : Finset Blk}

def weightAt (D : DCutoff) (Δ g μ : ℝ) (L n m : ℕ) (f : Test) (q : ℕ) :=
  gibbs D Δ g μ (side L (n+m) q) (bareSource ((L:ℝ)^n) Δ f)

def sample (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (F : Sm → ℝ) (q : ℕ) :=
  avg (γ q) (W q) F

def localLimit (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (F : Sm → ℝ) :=
  limUnder atTop (sample γ W F)

theorem inserted_limit (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε)
    (hc : A.Critical g μ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q))
    (hf : HasCompactSupport f) {r : ℕ} (hr : Encloses (blocks r) f)
    {x : Blk} {k : Family A} (hk : Volume.Input A P.κ {x} k)
    (hX : ∀ Y, ¬Y ⊆ X → ∀ φ, values k Y φ = 0)
    {F : Sm → ℝ} (he : ∀ φ, observable A g μ X (values k) φ = (F φ : ℂ))
    (hF : ∀ q, Integrable (fun φ => weightAt D (BMS.scalingDimension ε) g μ P.L n m f q φ *
      F φ) (γ q)) :
    Tendsto (sample γ (weightAt D (BMS.scalingDimension ε) g μ P.L n m f) F) atTop
      (𝓝 ((inserted A g μ n m (blocks r) f (offset A n f) (values k)).re /
        laplace A g μ n m r f)) := by
  let Δ := BMS.scalingDimension ε
  let W := weightAt D Δ g μ P.L n m f
  let Z := fun q => ∫ φ, Real.exp (-D.V Δ g μ (side P.L (n+m) q) φ) ∂γ q
  let M := fun q => ∫ φ, W q φ * F φ ∂γ q
  have h0 (q) : Z q ≠ 0 := by
    have := (law q).1
    exact (integral_exp_pos (D.integrable_density hg Δ μ _)).ne'
  have eq (q : ℕ) (φ : Sm) : observable A g μ X (values k) φ * (W q φ : ℂ) =
      ((W q φ * F φ : ℝ) : ℂ) := by rw [he,Complex.ofReal_mul,mul_comm]
  have hi' : ∀ᶠ q in atTop, Integrable
      (fun φ => observable A g μ X (values k) φ * (W q φ : ℂ)) (γ q) := by
    simp only [eq]; exact Eventually.of_forall fun q => (hF q).ofReal
  have hnum := hi A g μ hg hc n m f hf _ (blocks_poly P.odd.pos _) hr _ (H_shift D (dim_lower A) P.L1.le n f)
    x X k hk hX γ law hi'
  change Tendsto (fun q => (∫ φ, observable A g μ X (values k) φ * (W q φ : ℂ) ∂γ q) /
    (Z q : ℂ)) _ _ at hnum
  have ht : Tendsto (fun q => M q / Z q) atTop
      (𝓝 (inserted A g μ n m (blocks r) f (offset A n f) (values k)).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hnum).congr fun q => ?_
    simp only [Function.comp_apply,eq,integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re,M]
  choose u hu using fun q => D.exists_cut Δ P.odd.pos hg μ n m q
  have hd := fixed_laplace hs hc hg n m hf hr hu
  have hz := vol_jensen P.odd.pos hg hu hf hd
  have hden : Tendsto (fun q => (∫ φ, W q φ ∂γ q)/Z q) atTop (𝓝 (laplace A g μ n m r f)) :=
    hd.congr fun q => (cut_laplace P.odd.pos hg (hu q) (law q) hf).2
  refine (ht.div hden (zero_lt_one.trans_le hz).ne').congr fun q => ?_
  rw [Pi.div_apply,div_div_div_cancel_right₀ (h0 q)]; rfl

lemma weight_um (hL : 1 ≤ L) (hg : 0 < g) (law : D.Gaussian Δ L (n+m) q (γ q))
    {C : Sm} (h : Ward1.GF (γ q) id C) (hf : HasCompactSupport f) (μ : ℝ) :
    Ward1.UM (γ q) (fun φ _ => weightAt D Δ g μ L n m f q φ) := by
  have := law.1
  have hp := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) n
  refine (Ward1.um_G (μ := μ) (c := D.P Δ 0 1 0) h (bareSource_BC hp Δ hf)
    (cellWeight_bc (side_positive hL (n+m) q)) (cellWeight_nonneg _) hg).congr fun φ _ => ?_
  exact (Gf_cell ..).symm

def powers (j k : ℕ) (x y : E3) (φ : Sm) :=
  (φ : E3 → ℝ) x ^ j * (φ : E3 → ℝ) y ^ k

lemma powers_int (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : D.Gaussian Δ L (n+m) q (γ q)) (hf : HasCompactSupport f) (μ : ℝ)
    (j k : ℕ) (x y : E3) :
    Integrable (fun φ => weightAt D Δ g μ L n m f q φ * powers j k x y φ) (γ q) := by
  have := law.1
  obtain ⟨C,_,h⟩ := gaussian_GF hL hd law
  have hw := weight_um hL hg law h hf μ
  have hy : Ward1.UM (γ q) (fun φ _ => (φ : E3 → ℝ) y) := by
    obtain ⟨hm,hb⟩ := h.um
    exact ⟨(ev_meas_at y).comp measurable_fst,fun p => by
      obtain ⟨B,hB⟩ := hb p
      exact ⟨B,fun _ => hB y⟩⟩
  exact (hw.mul ((h.um.pow j).mul (hy.pow k))).integrable x

end
end ConformalPhi4.Limit
