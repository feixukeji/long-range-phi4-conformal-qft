import ConformalPhi4.Limit.FixedWindow

/-! 先固定向量场的截断，再取环面体积极限。等式右端的空间核与 q 无关。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (DD KK VF BC)
variable {D : DCutoff} {a Δ g μ : ℝ} {L n m q M : ℕ} {C : Sm} {j χ : E3 → ℝ}
  {K U : E3 → E3 → ℝ} {γ : Measure Sm} {f k : Test} {ν : Law}

lemma remove_cell (h : ∀ x y, χ x * χ y * K x y = U x y)
    (hj : ∀ x, j x ≠ 0 → χ x = 1) (γ : Measure Sm) (W : Sm → ℝ)
    (Δ g μ c p : ℝ) (s : E3 → ℝ) :
    rhs γ W Δ g μ c p χ s j K = rhs γ W Δ g μ c p 1 s j U := by
  have hp : pairV g μ c χ K = pairV g μ c 1 U := by
    funext φ
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [Pi.one_apply]
    simp only [one_mul,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only; rw [← h]; ring
  have hs : sourcePair j K = sourcePair j U := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : j x = 0
    · rw [hx,zero_mul,zero_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hy : j y = 0
    · rw [hy,zero_mul,zero_mul]
    rw [← h,hj x hx,hj y hy,one_mul,one_mul]
  have hc : cross γ W g μ c χ j K = cross γ W g μ c 1 j U := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : j x = 0
    · rw [hx,zero_mul,zero_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [Pi.one_apply]
    rw [← h,hj x hx,one_mul,one_mul,mul_assoc]
  rw [rhs,rhs,hp,hs,hc]

def windowRhs (D : DCutoff) (hd : 1 ≤ 2*Δ) (_hL : 1 ≤ L) (M q : ℕ)
    (γ : Measure Sm) (g μ : ℝ) (ha : 0 < a) (α : ℝ) (b : R3) (j : E3 → ℝ) :=
  let s := ((L:ℝ)^M)⁻¹
  let hs : 0 ≤ s := by unfold s; positivity
  rhs γ (gibbs D Δ g μ (side L M q) j) Δ g μ (D.P Δ 0 1 0) (D.P Δ s 1 0)
    1 (sigma ha α b) j (windowK D hd hs ha α b)

theorem window_ward (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : D.Gaussian Δ L M q γ) (hj : BC j) (μ : ℝ)
    (ha : 0 < a) (hap : a ≤ side L M q) (hq : 1 ≤ q) (α : ℝ) (b : R3)
    (hjs : ∀ x, j x ≠ 0 → ‖euclid x‖ ≤ a/8) :
    avg γ (gibbs D Δ g μ (side L M q) j)
      (variation Δ (truncated ha α b) (sigma ha α b) j) =
      windowRhs D hd hL M q γ g μ ha α b j := by
  obtain ⟨C,hC,h⟩ := gaussian_GF hL hd law
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hs := inv_le_one_of_one_le₀ (one_le_pow₀ hl (n := M))
  have ht : 1 ≤ ((L:ℝ)^M)⁻¹ * (side L M q/4) := by
    have hp : 0 < (L:ℝ)^M := by positivity
    rw [side,← mul_div_assoc, mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hχ (x) (hx : j x ≠ 0) : cellWeight (side L M q) x = 1 := by
    apply cell_small
    have h : ‖x‖ ≤ ‖euclid x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid x) i
    linarith [hjs x hx]
  exact (finite_ward hL hg law h hj μ (fixed_vf ha hap α b)).trans
    (remove_cell (window_kernel D hd (by positivity) hs ha hap hC ht α b) hχ ..)

def windowDifference (D : DCutoff) (hd : 1 ≤ 2*Δ) (hL : 1 ≤ L) (n m q : ℕ)
    (γ : Measure Sm) (g μ : ℝ) (ha : 0 < a) (α : ℝ) (b : R3) (f : Test) :=
  let Λ := (L:ℝ)^n
  let F := windowRhs D hd hL (n+m) q γ g μ ha α (Λ⁻¹ • b)
  F (bareSource Λ Δ f) - F 0

theorem window_response (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (h : D.IsCut Δ g μ L n m q ν) (law : D.Gaussian Δ L (n+m) q γ)
    (hf : HasCompactSupport f) (ha : 0 < a) (hap : a ≤ side L (n+m) q) (hq : 1 ≤ q)
    (ht : ∀ x ∈ tsupport f, (L:ℝ)^n * ‖x‖ ≤ a/8)
    {α : ℝ} {b : R3} (hk : ∀ x, k x = dual Δ α b f x) :
    response ν f k = windowDifference D hd hL n m q γ g μ ha α b f := by
  let Λ := (L:ℝ)^n
  have hp : 0 < Λ := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  have hj (x) (hx : bareSource Λ Δ f x ≠ 0) : ‖euclid x‖ ≤ a/8 := by
    have h : f (Λ⁻¹ • euclid x) ≠ 0 := by
      rw [bareSource,nextSource,Function.comp_apply,map_smul euclid] at hx
      exact right_ne_zero_of_mul hx
    have hv : Λ * ‖Λ⁻¹ • euclid x‖ ≤ a/8 := ht _ (subset_tsupport _ h)
    rwa [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_inv_cancel_left₀ hp.ne'] at hv
  have e := window_ward hL hd hg law (bareSource_BC hp Δ hf) μ ha hap hq α (Λ⁻¹ • b) hj
  have e₀ := window_ward hL hd hg law (located_zero ∅).1 μ ha hap hq α (Λ⁻¹ • b)
    (by simp)
  have hz : windowRhs D hd hL (n+m) q γ g μ ha α (Λ⁻¹ • b) 0 = 0 := by
    rw [← e₀]; simp [avg,variation]
  rw [cut_response hL hg h law hf k,← funext (variation_scaled ha hp α b ht hk),e]
  exact (sub_eq_self.mpr hz).symm

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {ε : ℝ}
  {A : D.Dynamics P ε}

theorem window_volume (h : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    {u : ℕ → Law} (hu : ∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q))
    [IsProbabilityMeasure ν] (hw : WeakLim u atTop ν)
    {γ : ℕ → Measure Sm} (law : ∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q))
    (hf : HasCompactSupport f) (ha : 0 < a)
    (ht : ∀ x ∈ tsupport f, (P.L:ℝ)^n * ‖x‖ ≤ a/8)
    {α : ℝ} {b : R3} (hk : ∀ x, k x = dual (BMS.scalingDimension ε) α b f x) :
    Tendsto (fun q => windowDifference D (dim_lower A) P.odd.pos n m q (γ q) g μ ha α b f)
      atTop (𝓝 (response ν f k)) := by
  have : ∀ q, IsProbabilityMeasure (u q) := by
    intro q
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hu q
    exact hp
  have hl := ((cut_moments h hc hg hu).mixed hw hf (dual_compact hf hk)).2.2
  obtain ⟨q,hq⟩ := exists_nat_ge a
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop q,eventually_ge_atTop 1] with t ht' h1
  have hb : a ≤ side P.L (n+m) t := hq.trans ((Nat.cast_le.mpr ht').trans
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ P.L1.le))))
  exact window_response P.odd.pos (dim_lower A) hg (hu t) (law t) hf ha hb h1 ht hk

end
end ConformalPhi4.Limit
