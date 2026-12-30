import ConformalPhi4.WardBulkDirections

/-! The derivative of Q times its potential factor, on one or two
blocks. The complex radius is shared by the two input norms. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open BMS.Wick Volume EndPoint FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
variable {X : Finset Blk} {y : Blk} {n : ℕ} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

lemma dotQ_off (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent)
    (h : ¬ IsPoly P.L 0 X ∨ 2 < X.card) :
    dotQ A g m n x X = fun _ => 0 := by
  funext φ
  rcases h with h|h
  · simp [dotQ,qChange,localQ,h]
  simp [dotQ,qChange,localQ,tX_empty h]

lemma dotQ_real (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) :
    RealData (dotQ A g m n x) := by
  intro X φ
  obtain ⟨hg,hm,hw,_⟩ := A.input_real g m n
  have hg' := Complex.conj_eq_iff_im.mpr hg
  have hm' := Complex.conj_eq_iff_im.mpr hm
  simp only [dotQ,qChange,cellChange,cellFactor,map_add,map_mul,map_ofNat,
    ← Complex.exp_conj,map_neg,hg',localQ_real hg' hw,localQ_real (map_one _) hw,
    dotG,dotM,Complex.conj_ofReal,potential_real hg' hm',
    potential_real (Complex.conj_ofReal _) (Complex.conj_ofReal _)]

include H in
lemma Critical.dotQ_regular (n : ℕ) (x : A.Tangent) (X : Finset Blk) :
    Regular (dotQ A g m n x X) := by
  by_cases hX : IsPoly P.L 0 X
  swap
  · rw [dotQ_off _ _ _ _ _ (.inl hX)]
    exact Regular.const _
  have ht := A.trace_bound hX.2
  let u := A.input g m n
  have hq (a : ℂ) := ht.localQ_regular (L := P.L) 0 a (H.finite n) (A.bounded_C X)
  have hv (a b : ℂ) := ht.potential_regular MeasurableSet.univ a b (Frame.variance₀ A)
  let hw := (hv u.g u.m).neg.exp
  exact (((Regular.const _).mul (hq 1)).mul hw).add
    ((hq u.g).mul (hw.mul (hv _ _).neg))

include H hX he hx in
theorem Critical.dotQ_local (n : ℕ) :
    let z := dotQ A g m n x X
    let r := D.center P.L ε
    fieldNorm A.S.rg.h P.κ z ≤ ENNReal.ofReal (P.CL*r^(1/2:ℝ)) ∧
    zeroFieldNorm A.S.rg.t z ≤ ENNReal.ofReal (P.CL*r^2) := by
  intro z r
  let u := A.input g m n
  let V := fun t : ℂ => qFactor (X := X) (hσ := A.S.rg.hσ) P.L (u.g + t*dotG A x)
    (u.m + t*dotM A x) (A.J.D.C:E3 → ℝ) u.w
  have ht := A.trace_bound hX.2
  have hq := ht.localQ_regular (L := P.L) 0 1 (H.finite n) (A.bounded_C X)
  have hd : JetChange 9 V z := q_change ht _ _ _ _ _ _ hq
  have hh (t) (ht : t ∈ Metric.sphere (0:ℂ) 10) :
      fieldNorm A.S.rg.h P.κ (V t) ≤ ENNReal.ofReal (P.CL*r^(1/2:ℝ)) ∧
      zeroFieldNorm A.S.rg.t (V t) ≤ ENNReal.ofReal (P.CL*r^2) := by
    have h := A.local_est.qBound 0 _ _ u.w (H.coupling_disk he hx n ht) (H.adm n).kernels
    exact ⟨(le_polymerNorm P.odd.pos le_rfl hX _).trans h.1,
      (le_polymerNorm P.odd.pos le_rfl hX _).trans h.2⟩
  have hp := P.Cp
  have hr : 0 < r := A.S.pos
  have h₁ := hd.field A.radius_pos (by norm_num : (0:ℝ) < 10)
    (by positivity : 0 ≤ P.CL*r^(1/2:ℝ)) (fun t ht => (hh t ht).1)
  have h₂ := hd.jet (zero_lt_one.trans_le A.ref_one) (by norm_num : (0:ℝ) < 10)
    (by positivity : 0 ≤ P.CL*r^2) 0 (fun t ht => (hh t ht).2)
  exact ⟨h₁.trans_eq (by congr 1; ring),h₂.trans_eq (by congr 1; ring)⟩

def qPrice (P : Plan N) (b : ℝ) :=
  (2:ℝ)^(9^3:ℕ) * (((P.L:ℝ)^5)^2 * b)

include H he hx in
theorem Critical.dotQ_large (n : ℕ) :
    Volume.large A 0 0 P.κ (dotQ A g m n x) ≤
      ENNReal.ofReal (qPrice P (P.CL*(D.center P.L ε)^(1/2:ℝ))) := by
  have h := P.Cp
  rw [qPrice,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_mul (by positivity)]
  refine pairs_cost P.odd.pos (a := fun Y => fieldNorm A.S.rg.h P.κ (dotQ A g m n x Y)) ?_ ?_
  · intro Y hy hc
    refine mul_le_mul ?_ (H.dotQ_local hy he hx n).1 zero_le zero_le
    rw [Fill.weight_base,Fill.base,Real.rpow_zero,one_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (one_le_pow₀ P.L1.le) hc)
  intro Y hy
  simp [dotQ_off A g m n x (X := Y) (.inr hy),fieldNorm]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
