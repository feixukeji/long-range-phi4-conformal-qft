import ConformalPhi4.Limit.Normalized

/-! 固定 x,y 的任意总次数不超过九的裸单项式的体积极限。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {f : Test} {n m j k : ℕ}
  {γ : ℕ → Measure Sm} {X : Finset Blk} {x y : E3}

lemma powers_mark (hc : A.Critical g μ) (he : P.A*ε ≤ 1)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hX : IsPoly P.L 0 X)
    (u v : X) (hx : x ∈ cube u.val.pos) (hy : y ∈ cube v.val.pos) (hj : j+k ≤ 9) :
    ∃ w : Family A, (∀ a ∈ X, Volume.Input A P.κ {a} w) ∧
      (∀ Y, Y ≠ X → ∀ φ, values w Y φ = 0) ∧
      large A 0 0 P.κ (values w) ≤ BMS.polymerWeight P.L 0 X * ENNReal.ofReal (monoCost A X (j+k)) ∧
      ∀ φ : Sm, observable A g μ X (values w) φ = (powers j k x y φ : ℂ) := by
  let h := A.trace_bound hX.2
  let l := pointLinear h u (BMS.zeroIndex 2) ⟨x,hx⟩
  let r := pointLinear h v (BMS.zeroIndex 2) ⟨y,hy⟩
  obtain ⟨hr,hb⟩ := monomial_jet l r (pointLinear_bound _ _ _ _) (pointLinear_bound _ _ _ _) (h_positive A).le j k
  obtain ⟨w,hw,hw',hn,hu⟩ := mark_of_monomial hc he hs hX hr hj hb
  refine ⟨w,hw,hw',hn,fun φ => ?_⟩
  let ψ := BMS.restrictSmooth A.S.rg.σ A.S.rg.hσ X φ
  have h₁ : l ψ = ((φ : E3 → ℝ) x : ℂ) := by
    change (BMS.fieldTrace ψ u (BMS.zeroIndex 2) x : ℂ) = _
    unfold ψ
    rw [BMS.trace_restrictSmooth φ u _ hx,show pa (BMS.zeroIndex 2).val φ = φ from pa_zero φ]
  have h₂ : r ψ = ((φ : E3 → ℝ) y : ℂ) := by
    change (BMS.fieldTrace ψ v (BMS.zeroIndex 2) y : ℂ) = _
    unfold ψ
    rw [BMS.trace_restrictSmooth φ v _ hy,show pa (BMS.zeroIndex 2).val φ = φ from pa_zero φ]
  rw [hu]
  change l ψ ^ j * r ψ ^ k = _
  rw [h₁,h₂,powers,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]

lemma two_points (x y : E3) : ∃ (r : ℕ) (u v : ↥(blocks r)), x ∈ cube u.val.pos ∧ y ∈ cube v.val.pos := by
  obtain ⟨r,hr⟩ := exists_nat_ge (max ‖x‖ ‖y‖ + 1)
  have h (z : E3) (hz : ‖z‖ ≤ max ‖x‖ ‖y‖) :
      Volume.block 0 (nearest (euclid z)) ∈ blocks r := by
    refine mem_blocks.mpr fun i => ?_
    have ht : |z i - (nearest (euclid z) i:ℝ)| ≤ 1/2 := nearest_bound (euclid z) i
    have hu : |z i| ≤ max ‖x‖ ‖y‖ := (norm_le_pi_norm z i).trans hz
    have hb : |(nearest (euclid z) i : ℝ)| ≤ r := by
      rw [abs_le] at ht hu ⊢
      constructor <;> linarith
    exact_mod_cast hb
  exact ⟨r,⟨_,h x (le_max_left ..)⟩,⟨_,h y (le_max_right ..)⟩,
    mem_cube.mpr (nearest_bound (euclid x)),mem_cube.mpr (nearest_bound (euclid y))⟩

def PowerLimits (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) :=
  ∀ (j k : ℕ), j+k ≤ 9 → ∀ x y : E3, Tendsto (sample γ W (powers j k x y)) atTop
    (𝓝 (localLimit γ W (powers j k x y)))

theorem powers_limit (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε)
    (he : P.A*ε ≤ 1) (ht : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (hc : A.Critical g μ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q))
    (hf : HasCompactSupport f) :
    PowerLimits γ (weightAt D (BMS.scalingDimension ε) g μ P.L n m f) := by
  obtain ⟨r,_,hr⟩ := common_region P.odd.pos hf.isCompact
  intro j k hj x y
  obtain ⟨s,u,v,hx,hy⟩ := two_points x y
  obtain ⟨w,hw,hw',_,he'⟩ := powers_mark hc he ht (blocks_poly P.odd.pos s) u v hx hy hj
  have h := inserted_limit hs hi hc hg law hf (hr f (Set.Subset.refl _)) (hw _ u.property)
    (fun Y hn => hw' Y (fun h => hn (h.le))) he'
    (fun q => powers_int P.odd.pos (dim_lower A) hg (law q) hf μ j k x y)
  rw [localLimit,h.limUnder_eq]
  exact h

theorem Input.powerLimits (h : Input D P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
      ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q)) →
      ∀ f : Test, HasCompactSupport f → PowerLimits γ (weightAt D (BMS.scalingDimension ε) g μ P.L n m f) := by
  filter_upwards [h.single,h.insertion,costs_small P 0 (d := 1) one_pos] with ε hs hi he
  exact fun _ _ _ hc hg _ _ _ law _ hf => powers_limit hs hi he.1 he.2.1 hc hg law hf

end
end ConformalPhi4.Limit
