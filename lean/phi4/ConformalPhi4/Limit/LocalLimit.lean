import ConformalPhi4.Limit.OffsetLimit

/-! 用于有限步支配收敛的逐聚合物条件。第一步移位之前保留 Gκ，
固定外场单独估计，以免在噪声上出现 G₄κ。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {r : ℕ} {f : Test}

abbrev Fld (A : D.Dynamics P ε) (X : Finset Blk) := BMS.Field A.S.rg.σ A.S.rg.hσ X
abbrev restrict (A : D.Dynamics P ε) (X : Finset Blk) := restrictSmooth A.S.rg.σ A.S.rg.hσ X
def major (A : D.Dynamics P ε) (X : Finset Blk) (ζ : Sm) := largeReg (2*P.κ) (restrict A X ζ)

def Controlled (A : D.Dynamics P ε) (w : Index A → Data A) : Prop :=
  ∀ X, Layer X → (∀ i, Regular (w i X)) ∧ (∀ φ, Converges A fun i => w i X φ) ∧
    ∀ φ : Fld A X, ∃ B ≥ (0:ℝ), ∀ i ζ, ‖w i X (restrict A X ζ + φ)‖ ≤ B * major A X ζ

lemma major_pos (A : D.Dynamics P ε) (X) (ζ) : 0 < major A X ζ := Real.exp_pos _

lemma controlled_of_bound {w : Index A → Data A} (h : ∀ i X, Regular (w i X))
    (hs : ∀ i, SupportedOnPolymers P.L 0 (w i))
    {B : ℝ} (hb : 0 ≤ B) (hn : ∀ i, large A 0 0 P.κ (w i) ≤ ENNReal.ofReal B)
    (ht : ∀ X, Layer X → ∀ φ, Converges A fun i => w i X φ) : Controlled A w := by
  intro X hx
  refine ⟨fun i => h i X,ht X hx,fun φ => ?_⟩
  have hp : 0 ≤ largeReg (2*P.κ) φ := (Real.exp_pos _).le
  refine ⟨B * largeReg (2*P.κ) φ,mul_nonneg hb hp,fun i ζ => ?_⟩
  by_cases hy : IsPoly P.L 0 X
  · have h₀ := (le_polymerNorm P.odd.pos le_rfl hy (fun X => fieldNorm A.S.rg.h P.κ (w i X))).trans (hn i)
    refine (value_bound (h i X) hb h₀ _).trans ?_
    rw [mul_assoc,mul_comm (largeReg (2*P.κ) φ)]
    exact mul_le_mul_of_nonneg_left (largeReg_add_le P.κp.le _ _) hb
  rw [hs i X hy,norm_zero]
  exact mul_nonneg (mul_nonneg hb hp) (major_pos ..).le

lemma bulk_controlled (A : D.Dynamics P ε) (he : P.A*ε ≤ 1) (k : ℕ) :
    Controlled A (bulk A k) := by
  have hp := A.S.pos
  have h₁ := P.Ap
  have h₂ := P.Cp
  refine controlled_of_bound (B := bulkCost A) ?_ ?_ (by unfold bulkCost; positivity)
    ?_ (fun X _ => bulk_limit A k X)
  · intro i X
    obtain ⟨Y,hY⟩ := i.2.property.1.represents (i.1+k)
    exact ⟨Y X,congrFun hY X⟩
  · intro i
    exact stepInputK_supported _ (i.2.property.1.adm (i.1+k)).support
  · intro i
    unfold bulkCost
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (i.2.property.1.input_bounds he (i.1+k)).1

lemma double_reg {σ : ℕ} {hσ : 2 ≤ σ} (a : ℝ) (x : BMS.Field σ hσ X) :
    largeReg (2*a) x = (largeReg a x)^2 := by
  rw [largeReg,largeReg,sq,← Real.exp_add]; congr 1; ring

theorem first_controlled (A : D.Dynamics P ε) (he : P.A*ε ≤ 1) (hf : BoundedTest R M f)
    (hR : R+2 ≤ (r:ℝ)) : Controlled A (first A (blocks r) f) := by
  intro X hx
  have h (i : Index A) := unit_bound i.2.property.1 he i.1 (blocks_poly P.odd.pos r)
  refine ⟨fun i => ?_,first_limit A he hf hR X,fun φ => ?_⟩
  · unfold first move
    simpa only [add_comm] using ((h i).1.2.2 X).shift (restrict A X (offset A i.1 f))
  let B := unitCost P.L (blocks r) (bulkCost A)
  let V := largeReg (2*P.κ) φ
  let T := shiftCost D P.κ M r
  have hb : 0 ≤ B := by unfold B unitCost; positivity
  refine ⟨B*(V^2*T^2),by positivity,fun i ζ => ?_⟩
  unfold first move
  by_cases hy : IsPoly P.L 0 X
  swap
  · rw [(h i).1.1 X hy,norm_zero]
    exact mul_nonneg (by positivity) (major_pos ..).le
  let H := restrict A X (offset A i.1 f)
  have h₀ := (le_polymerNorm P.odd.pos le_rfl hy (fun X => fieldNorm A.S.rg.h P.κ
    (unitMark A i.2.val.1 i.2.val.2 i.1 (blocks r) X))).trans (h i).2
  have h₁ : largeReg (2*P.κ) (φ+H) ≤ V^2*T^2 := by
    refine (largeReg_add_le (mul_nonneg zero_le_two P.κp.le) φ H).trans ?_
    rw [double_reg (2*P.κ),double_reg (2*P.κ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
      (offset_reg A i.1 hf hR hx) 2) (sq_nonneg _)
  rw [add_assoc]
  refine (value_bound ((h i).1.2.2 X) hb h₀ _).trans ?_
  rw [mul_assoc,mul_comm (V^2*T^2)]
  exact mul_le_mul_of_nonneg_left ((largeReg_add_le P.κp.le _ _).trans
    (mul_le_mul_of_nonneg_left h₁ (major_pos ..).le)) hb

lemma Controlled.meas {w : Index A → Data A} (h : Controlled A w) (hx : Layer X)
    (φ : Fld A X) (i : Index A) :
    Measurable (fun ζ => w i X (restrict A X ζ + φ)) := by
  obtain ⟨U,hU⟩ := (h X hx).1 i
  rw [← hU]
  exact U.shift_measurable φ

lemma major_product (A : D.Dynamics P ε) (Y : Finset Blk) (S : Finset (Finset Blk))
    (hd : (↑S : Set (Finset Blk)).PairwiseDisjoint id)
    (hu : Polymer.U S ⊆ Y) (ζ : Sm) :
    ∏ X ∈ S, major A X ζ ≤ major A Y ζ := by
  simp only [major,restrict,largeReg_restrictSmooth]
  let U := fun x => Real.exp (2*P.κ * ∑ a ∈ (mi A.S.rg.σ).filter (· ≠ 0), qI x (pa a) ζ)
  rw [← show (∏ x ∈ Polymer.U S, U x) = ∏ X ∈ S, ∏ x ∈ X, U x from prod_biUnion hd]
  refine prod_le_prod_of_subset_of_one_le hu (fun _ _ => (Real.exp_pos _).le) ?_
  have h := P.κp
  exact fun x _ _ => Real.one_le_exp
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => qI_nonneg ..))

end
end ConformalPhi4.Limit
