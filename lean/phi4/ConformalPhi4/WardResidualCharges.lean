import ConformalPhi4.WardSparePrice

/-! The intersection term from the second scalar, with the actual
residual at the new layer and the size of the insertion at the old layer. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}
variable (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (Q : Change F k j (sourceBound U.src T))
variable {c s δ : ℝ}

lemma Charges.smul {v : A.RealV} (h : Charges odd s w d c b e v) (r : ℝ) :
    Charges odd s (|r| * w) d c b e (r • v) := by
  constructor
  · simp only [Submodule.coe_smul_of_tower,PairPlan.component_smul,map_smul_eq_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h.same (abs_nonneg r)).trans_eq (by ring)
  · simp only [Submodule.coe_smul_of_tower,PairPlan.component_smul,map_smul_eq_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h.cross (abs_nonneg r)).trans_eq (by ring)

lemma Charges.even_scalar {v : A.RealV} (h : Charges false s w d c b e v)
    {r : ℝ} (hr : odd → r = 0) :
    Charges odd s (|r| * w) d c b e (r • v) := by
  cases odd
  · exact h.smul r
  · rw [hr rfl,abs_zero,zero_mul,zero_smul]
    constructor <;> simp [component]

lemma Charges.zero (odd : Bool) (s d c b e : ℝ) :
    Charges (A := A) odd s 0 d c b e 0 := by
  constructor <;> simp [component]

include hu hT hC hstep hj ht in
theorem residual_collect {z z' : A.RealV} (u : A.RealV)
    (hz : A.realEven z = z) (hz' : Anchored.size z.val ≤ unitCap P)
    (hz'' : Spare z'.val a)
    (hs' : 0 ≤ s) (hs₁ : s ≤ 1) (ht' : mass j ≤ T*s)
    (hd : |d| ≤ 2*scalarPrice P * Anchored.size u.val)
    (hy : y.lev = 0) (hg : δ = 0 ∨ BlockGap {y} {Δ₀} δ) (c : ℝ) :
    let V := F.residualStep Q c d z z' u
    let W := residualPrice P C a (sourceBound U.src T) T
    let G := fillPrice P {y} * (2:ℝ)^(-δ/2)
    ∃ v : A.RealV, v.val.val = contact A g m (k+1) {y} V.val.val ∧
      Charges false s (G*W) d c (Anchored.size u.val)
        (Anchored.size (A.realEven u).val) v := by
  intro V W G
  have hj' : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨h₁,h₂⟩ := F.residual_spare hu hC hstep hj ht Q c d u hz hz' hz''
  obtain ⟨h₃,h₄⟩ := charge_arithmetic (P := P) (c := c) hC hz''.1
    (sourceBound_pos U.src T).le hT hs' hs₁ hj' ht' (apply_nonneg _ _)
    (apply_nonneg Anchored.size (A.realEven u).val) hd
  obtain ⟨v,hv,hb,he⟩ := collect_spare F.critical (y := Δ₀) rfl (Wick.single_poly P.L hy)
    F.small F.units hg V (h₁.mono h₃) (h₂.mono h₄)
    (mem_union_right _ (mem_singleton_self Δ₀)) (k+1)
  refine ⟨v,hv,⟨?_,?_⟩⟩
  · exact he.trans_eq (by unfold G W; ring)
  · exact ((PairPlan.component_size true v.val).trans hb).trans_eq (by unfold G W; ring)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
