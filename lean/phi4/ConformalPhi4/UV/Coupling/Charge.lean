import ConformalPhi4.UV.Coupling.Ten

/-! 取 B1 的扩大参数。在有限支集上对改变的块求和，
乘积权的代价是支集大小乘以一个逐层趋零的数。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k : ℕ}

def G (P : Plan N) (X : Finset Blk) (ζ : Sm) :=
  largeReg (5*P.κ) (restrictSmooth 6 (by decide) X ζ)

def Higher (O : Orbit P ε) :=
  ∀ (J : O.S.rg.Shell) X, (∀ x ∈ X, x.lev = 0) →
    Integrable (fun ζ => (G P X ζ)^2) J.M.P ∧
    (∫ ζ, (G P X ζ)^2 ∂J.M.P) ≤ 2^X.card

theorem higher (hp : ComparisonPlan P) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ O : Orbit P e, Higher O := by
  obtain ⟨a,b,c,e,he,h⟩ := hp.enlarged
  filter_upwards [Ioc_mem_nhdsGT he] with ε hε O J X hx
  obtain ⟨hi,_,_,hb,_⟩ := (h ε hε _ O.S.coupling_range J.D J.M).regulator X 0 hx 0
  have hz : gradientEnergy (0 : BMS.Field 6 (by decide) X) = 0 := by simp [gradientEnergy]
  have he (ζ) : (G P X ζ)^2 = largeReg (10*P.κ) (restrictSmooth 6 (by decide) X ζ) := by
    unfold G largeReg
    rw [pow_two,← Real.exp_add]; congr 1; ring
  simp only [add_zero,largeReg,hz,mul_zero,Real.exp_zero,mul_one] at hi hb
  simp_rw [he]
  exact ⟨hi,hb⟩

def weightedDefect (O : Orbit P ε) (X : Finset Blk) (k : ℕ) (ζ : Sm) :=
  (∑ x ∈ X, charge O k x ζ) * (G P X ζ + G P X (linked O k ζ))

def defectBound (O : Orbit P ε) (J : O.S.rg.Shell) (n k : ℕ) :=
  (n:ℝ) * (Real.sqrt (price O J k) * Real.sqrt (2^n) * 2)

theorem defectBound_zero (O : Orbit P ε) (J : O.S.rg.Shell) (n : ℕ) :
    Tendsto (defectBound O J n) atTop (𝓝 0) := by
  simpa [defectBound] using! (((price_zero O J).sqrt.mul_const
    (Real.sqrt (2^n))).mul_const 2).const_mul (n:ℝ)

lemma charge_pos (O : Orbit P ε) (k x ζ) : 0 ≤ charge O k x ζ := (defect_range O k _).1

lemma weightedDefect_pos (O : Orbit P ε) (X : Finset Blk) (k ζ) : 0 ≤ weightedDefect O X k ζ :=
  mul_nonneg (sum_nonneg fun _ _ => charge_pos ..)
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem weightedDefect_bound (h : Higher O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hk : k ≠ 0) (hx : ∀ x ∈ X, x.lev = 0) {n : ℕ} (hn : X.card ≤ n) :
    Integrable (weightedDefect O X k) J.M.P ∧ (∫ ζ, weightedDefect O X k ζ ∂J.M.P) ≤ defectBound O J n k := by
  have hm : Measurable (linked O k) := smooth_meas _ _
  obtain ⟨hi,hb⟩ := h J X hx
  obtain ⟨hi',hb'⟩ := h (O.J k) X hx
  have he : J.M.P.map (linked O k) = (O.J k).M.P := hj.coupled hg hk
  rw [← he] at hi' hb'
  rw [integral_map hm.aemeasurable hi'.aestronglyMeasurable] at hb'
  have hv : Integrable (fun ζ => (G P X (linked O k ζ))^2) J.M.P := hi'.comp_measurable hm
  let F := fun x ζ => charge O k x ζ * (G P X ζ + G P X (linked O k ζ))
  let m := Real.sqrt (price O J k) * Real.sqrt (2^n) * 2
  have hpow : (2:ℝ)^X.card ≤ 2^n := pow_le_pow_right₀ one_le_two hn
  have ht (x) : Integrable (F x) J.M.P ∧ (∫ ζ, F x ζ ∂J.M.P) ≤ m := by
    obtain ⟨hu,hc⟩ := charge_cost O J k x
    obtain ⟨i₁,b₁⟩ := Source.weighted (G := G P X) hu hc.le (fun _ => (Real.exp_pos _).le)
      hi (hb.trans hpow)
    obtain ⟨i₂,b₂⟩ := Source.weighted (G := fun ζ => G P X (linked O k ζ)) hu hc.le
      (fun _ => (Real.exp_pos _).le) hv (hb'.trans hpow)
    simp_rw [abs_of_nonneg (charge_pos O k x _)] at i₁ b₁ i₂ b₂
    simp only [F,mul_add]
    rw [integral_add i₁ i₂]
    exact ⟨i₁.add i₂,(add_le_add b₁ b₂).trans_eq (by unfold m; ring)⟩
  have ee : weightedDefect O X k = fun ζ => ∑ x ∈ X, F x ζ := by
    funext ζ; rw [weightedDefect,sum_mul]
  rw [ee,integral_finsetSum _ (fun x _ => (ht x).1)]
  refine ⟨integrable_finsetSum _ (fun x _ => (ht x).1),
    (sum_le_sum (fun x _ => (ht x).2)).trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by unfold m; positivity)

end
end ConformalPhi4.Flow.FC.UV.Coupling
