import ConformalPhi4.Point.AllPowers

/-! 任意阶、任意固定构型（含对角线）的裸场积可以装入
一个有限区域，得到去体积极限。这里不从这个区域估计尺度依赖。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {X : Finset Blk}
  {n k m : ℕ} {F : Dynamics.Frame A g μ C B} {U : PairPlan P} {ν : Law}

def productAt (y : Fin n → E3) (φ : Sm) := ∏ i, (φ:E3 → ℝ) (y i)

theorem contain_points (y : Fin n → E3) :
    ∃ r : ℕ, ∃ b : Fin n → ↥(blocks r), ∀ i, y i ∈ cube (b i).val.pos := by
  obtain ⟨R,hR⟩ := (Set.finite_range y).isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  obtain ⟨r,hr⟩ := exists_nat_ge (R+1)
  have h (i) : Volume.block 0 (nearest (euclid (y i))) ∈ blocks r := by
    refine mem_blocks.mpr fun j => ?_
    have hv : |y i j - (nearest (euclid (y i)) j:ℝ)| ≤ 1/2 := nearest_bound (euclid (y i)) j
    have hu : |y i j| ≤ R := (norm_le_pi_norm (y i) j).trans (hR _ (Set.mem_range_self i))
    have hb : |(nearest (euclid (y i)) j : ℝ)| ≤ r :=
      abs_le.mpr (by constructor <;> linarith [abs_le.mp hv,abs_le.mp hu])
    exact_mod_cast hb
  exact ⟨r,fun i => ⟨_,h i⟩,fun i => mem_cube.mpr (nearest_bound (euclid (y i)))⟩

theorem mark_product (d : WardCase F U ν) (hX : IsPoly P.L 0 X)
    (y : Fin n → E3) (b : Fin n → X) (hy : ∀ i, y i ∈ cube (b i).val.pos) :
    ∃ w : Family A, (∀ x ∈ X, Volume.Input A P.κ {x} w) ∧
      (∀ Y, Y ≠ X → ∀ φ, values w Y φ = 0) ∧
      large A 0 0 P.κ (values w) ≤ polymerWeight P.L 0 X * ENNReal.ofReal (allMonoCost A X n) ∧
      ∀ φ : Sm, observable A g μ X (values w) φ = (productAt y φ : ℂ) := by
  have H := A.trace_bound hX.2
  let l := fun i => pointLinear H (b i) (zeroIndex 2) ⟨y i,hy i⟩
  have hr (i) : Regular (fun φ => l i φ) :=
    Regular.of_comp (f := id) (l i) (pointLinear_bound _ _ _ _) contDiff_id
  let u := fun φ => ∏ i, l i φ
  have hu (φ) : fieldJet A.S.rg.h u φ ≤
      ENNReal.ofReal ((directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^n) := by
    refine (fieldJet_prod_le (h_positive A).le univ (fun i _ => hr i) φ).trans ?_
    have h := prod_le_prod' (s := univ)
      (fun i _ => linear_jet (l i) (pointLinear_bound _ _ _ _) (h_positive A).le φ)
    rw [prod_const,card_univ,Fintype.card_fin] at h
    rw [ENNReal.ofReal_pow
      (add_nonneg (apply_nonneg _ _) (h_positive A).le)]
    exact h
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  obtain ⟨w,hw,ho,hb,he⟩ := allMonomial_mark F.critical F.small.1.1 h₀ hX
    (Regular.prod univ (fun i _ => hr i)) hu
  refine ⟨w,hw,ho,hb,fun φ => ?_⟩
  rw [he,productAt,Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  change (fieldTrace (restrictSmooth _ _ X φ) (b i) (zeroIndex 2) (y i) : ℂ) = _
  rw [trace_restrictSmooth _ _ _ (hy i),show pa (zeroIndex 2).val φ = φ from pa_zero φ]

open Ward1 (UM)

lemma product_int {γ : Measure Sm} {w : Sm → ℝ} [IsProbabilityMeasure γ]
    (hw : UM γ (fun φ _ => w φ)) (h : UM γ (fun φ x => (φ:E3 → ℝ) x))
    (y : Fin n → E3) : Integrable (fun φ => w φ * productAt y φ) γ := by
  have hu (x : E3) : UM γ (fun φ _ => (φ : E3 → ℝ) x) := by
    obtain ⟨hm,hb⟩ := h
    exact ⟨(ev_meas_at x).comp measurable_fst,fun p => by
      obtain ⟨B,hB⟩ := hb p
      exact ⟨B,fun _ => hB x⟩⟩
  have hh (S : Finset (Fin n)) : UM γ (fun φ _ => w φ * ∏ i ∈ S, (φ:E3 → ℝ) (y i)) := by
    induction S using Finset.induction_on with
    | empty => simpa using hw
    | @insert i S hi ih =>
      simp only [prod_insert hi,mul_left_comm (w _)]
      exact (hu _).mul ih
  exact (hh univ).integrable 0

def rawMoment (d : LimitData A g μ ν) (k m : ℕ) (y : Fin n → E3) :=
  localLimit (d.gaussian k m) (weightAt D (scalingDimension ε) g μ P.L k m 0) (productAt y)

theorem product_volume (d : WardCase F U ν) (k m : ℕ) (y : Fin n → E3) :
    Tendsto (sample (d.data.gaussian k m) (weightAt D (scalingDimension ε) g μ P.L k m 0)
      (productAt y)) atTop (𝓝 (rawMoment d.data k m y)) := by
  obtain ⟨_,_,_,hs,hi,_⟩ := d.ready
  obtain ⟨r,b,hb⟩ := contain_points y
  obtain ⟨w,hw,ho,_,he⟩ := mark_product d (blocks_poly P.odd.pos r) y b hb
  obtain ⟨x,hx⟩ := (blocks_poly P.odd.pos r).1.1
  have hf : HasCompactSupport (0:Test) := HasCompactSupport.zero
  obtain ⟨s,_,hr⟩ := common_region P.odd.pos hf.isCompact
  have h := inserted_limit hs hi F.critical d.positive (d.data.law k m) hf
    (hr 0 (Set.Subset.refl _)) (hw x hx) (fun Y hn => ho Y (fun e => hn e.le)) he
    (fun q => by
      have := (d.data.law k m q).1
      obtain ⟨_,_,hG⟩ := gaussian_GF P.odd.pos (dim_lower A) (d.data.law k m q)
      exact product_int (weight_um P.odd.pos d.positive (d.data.law k m q) hG hf μ) hG.um y)
  rw [rawMoment,localLimit,h.limUnder_eq]
  exact h

end
end ConformalPhi4.Limit
