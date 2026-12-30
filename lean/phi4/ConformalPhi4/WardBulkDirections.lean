import ConformalPhi4.WardBulkInitial
import ConformalPhi4.WardBulkLocalChange
import ConformalPhi4.WardBulkCauchy

/-! Normalized physical directions on the trajectory. A change of norm
at most one tenth leaves a complex disk of radius ten. -/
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

def dotG (A : D.Dynamics P ε) (x : A.Tangent) : ℂ := (A.S.rg.a*x.2.1 : ℝ)
def dotM (A : D.Dynamics P ε) (x : A.Tangent) : ℂ := (A.S.rg.b*x.1 : ℝ)
def dotR (A : D.Dynamics P ε) (x : A.Tangent) : A.S.rg.Rem := A.S.rg.r • x.2.2

def dotCell (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (y : Blk) :=
  cellChange (X := {y}) (hσ := A.S.rg.hσ) (A.input g m n).g (A.input g m n).m
    (dotG A x) (dotM A x) (Frame.variance₀ A)

def dotQ (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) : Data A :=
  fun X => qChange P.L (A.input g m n).g (A.input g m n).m (dotG A x) (dotM A x)
    (A.J.D.C:E3 → ℝ) (A.input g m n).w (X := X)

def dotK (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) : Data A :=
  dotQ A g m n x + (dotR A x).val

include H he hx in
lemma Critical.coupling_disk (n : ℕ) {z : ℂ} (hz : z ∈ Metric.sphere (0:ℂ) 10) :
    InCouplingRange P.A (D.center P.L ε) (1/6)
      ((A.input g m n).g + z * dotG A x) ((A.input g m n).m + z * dotM A x) := by
  have hz' : ‖z‖ = 10 := by simpa [Metric.mem_sphere] using hz
  have hv : A.S.rg.size (A.path g m n) + ‖z‖ * A.S.rg.size (A.S.rg.physical x) ≤ 2 := by
    rw [RG.physical_norm,hz']
    linarith only [hx,show A.S.rg.size (A.path g m n) ≤ 1/4 from H.1 n]
  have h := (A.S.rg.line_adm A.budget.box _ _ _ hv).couplings
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge A.S.pos (A.S.range.2.trans he.1.1) (by norm_num)) P.Ap.le)⟩

lemma dotCell_regular (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (y : Blk) :
    Regular (dotCell A g m n x y) := by
  have ht := A.trace_bound (X := {y}) (i := y.lev) (by simp)
  exact (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp.mul
    (ht.potential_regular MeasurableSet.univ _ _ _).neg

lemma dotCell_real (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (y : Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {y}) :
    conj (dotCell A g m n x y φ) = dotCell A g m n x y φ := by
  have h := A.input_real g m n
  simp only [dotCell,cellChange,cellFactor,map_mul,← Complex.exp_conj,map_neg,
    potential_real (Complex.conj_eq_iff_im.mpr h.1) (Complex.conj_eq_iff_im.mpr h.2.1),
    dotG,dotM,potential_real (Complex.conj_ofReal _) (Complex.conj_ofReal _)]

include H he hx in
theorem Critical.dotCell_good (n : ℕ) (hy : y.lev = 0) :
    BMS.Unit.Good {y} A.S.rg.h A.S.rg.t (dotCell A g m n x) := by
  intro l hl
  have hy₀ : l.lev = 0 := by rw [mem_singleton.mp hl]; exact hy
  have hy' : ∀ i ∈ ({l} : Finset Blk), i.lev = 0 := by simpa using hy₀
  have ht := A.trace_bound hy'
  refine ⟨dotCell_regular ..,fun φ => ?_⟩
  let E := fun z => cellFactor (hσ := A.S.rg.hσ) (X := {l})
    ((A.input g m n).g+z*dotG A x) ((A.input g m n).m+z*dotM A x) (Frame.variance₀ A)
  have hd : JetChange 9 E (dotCell A g m n x l) := cell_change ht _ _ _ _ _
  have hh (z) (hz : z ∈ Metric.sphere (0:ℂ) 10) :
      fieldJet A.S.rg.h (E z) φ ≤ ENNReal.ofReal 2 ∧ fieldJet A.S.rg.t (E z) φ ≤ ENNReal.ofReal 2 := by
    have hv := (A.local_est.stability _ _ hy' (blockRegion {l}) (region_meas _)
      (Set.Subset.refl _) _ _ (H.coupling_disk he hx n hz)).1
    rw [potential_full] at hv
    have h₁ := Joint.cap A.S.pos hv φ
    have h₂ := star_stable hv φ
    rw [card_singleton,pow_one] at h₂
    rw [ENNReal.ofReal_ofNat]
    exact ⟨h₁,h₂⟩
  have hp : 0 < A.S.rg.t := zero_lt_one.trans_le A.ref_one
  exact ⟨(hd.jet A.radius_pos (by norm_num) (by norm_num) φ (fun z hz => (hh z hz).1)).trans
    (by norm_num),(hd.jet hp (by norm_num) (by norm_num) φ (fun z hz => (hh z hz).2)).trans
    (by norm_num)⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
