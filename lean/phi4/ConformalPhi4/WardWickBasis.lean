import ConformalPhi4.WardWickGlobal
import ConformalPhi4.WardWickUniform
import ConformalPhi4.WardRowsFamily

/-! Actual one-block Wick vectors on the entire autonomous trajectory.
The field bound carries one inverse power of ε, including for degree four. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open BMS.Wick
variable (H : A.Critical g m) (he : P.A*ε ≤ 1)
  (j : Power) {z : E3} (hy : y.lev = 0) (hz : z ∈ cube y.pos)

def wickData (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) (j : Power) :
    RemainderData A.S.rg.σ A.S.rg.hσ :=
  atom y z j (A.input g m k).g (A.input g m k).m ((A.J.D.C : E3 → ℝ) 0)

def vectorH (P : Plan N) (j : Power) :=
  (P.L:ℝ)^5 * (Projection.growth P.c P.G j.degree * 2 * ceiling N.K₁ (P.c^4/N.lo))

def vectorT (P : Plan N) := (P.L:ℝ)^5 * (ceiling N.K₁ ((P.L:ℝ)^4) * 2)

theorem vector_pos (P : Plan N) (j : Power) : 0 < vectorH P j ∧ 0 < vectorT P := by
  have h := zero_lt_one.trans P.L1
  have ha := Projection.growth_pos P.cp P.G j.degree
  have ht := ceiling_pos N.kp.le (by positivity : (0:ℝ) ≤ (P.L:ℝ)^4)
  have hp := N.lo_pos
  have hf := ceiling_pos N.kp.le (by positivity : 0 ≤ P.c^4/N.lo)
  unfold vectorH vectorT
  constructor <;> positivity

lemma c_bound (A : D.Dynamics P ε) : |(A.J.D.C : E3 → ℝ) 0| ≤ N.K₁ := by
  rw [← A.next]
  exact A.J.cp_bound

include hy hz in
theorem stable_atom (A : D.Dynamics P ε) (a b : ℂ)
    (hs : StablePotential (X := {y}) (hσ := A.S.rg.hσ) A.S.rg.h A.S.rg.t (D.center P.L ε)
      (blockRegion {y}) (potential Set.univ a b ((A.J.D.C : E3 → ℝ) 0))) :
    ∃ w : A.V y, w.val = atom y z j a b ((A.J.D.C : E3 → ℝ) 0) ∧
      ε * Anchored.size w ≤ vectorH P j ∧ Anchored.starNorm w ≤ vectorT P := by
  let B := A.trace_bound (X := {y}) (i := 0) (by simpa using hy)
  let v := (A.J.D.C : E3 → ℝ) 0
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  obtain ⟨hh,ht⟩ := norm_weight (anchor y) hz j B A.local_est P.κp.le A.S.pos P.cp
    P.odd.pos (single_poly P.L hy) (by simp) (B.potential_regular MeasurableSet.univ _ _ _) hs v
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (j.cost_fin _ _)) hh
  have hs := ne_top_of_le_ne_top (ENNReal.mul_ne_top (j.cost_fin _ _) (by finiteness)) ht
  let w : A.V y := ⟨atom y z j a b v,anchored hy hz B hf hs⟩
  obtain ⟨h₀,h₁⟩ := vector_pos P j
  have hL := zero_lt_one.trans P.L1
  have hn := N.lo_pos
  have hc := P.cp
  have hg := Projection.growth_pos P.cp P.G j.degree
  have hb := ceiling_pos N.kp.le (by positivity : 0 ≤ P.c^4/N.lo)
  have hb' := ceiling_pos N.kp.le (by positivity : (0:ℝ) ≤ (P.L:ℝ)^4)
  refine ⟨w,rfl,(ENNReal.ofReal_le_ofReal_iff h₀.le).mp ?_,(ENNReal.ofReal_le_ofReal_iff h₁.le).mp ?_⟩
  · rw [ENNReal.ofReal_mul hε.le,Anchored.size_eq]
    have h₁ := atom_cost (hσ := A.S.rg.hσ) (y := y) (j := j) (z := z) (g := a)
      (m := b) (v := v) P.L 0 A.S.rg.h (some P.κ)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hh zero_le)
    refine (mul_le_mul_of_nonneg_left h₂ zero_le).trans ?_
    rw [card_singleton,pow_one,mul_left_comm,mul_left_comm (ENNReal.ofReal ε),vectorH,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (P.L:ℝ)^5),
      ENNReal.ofReal_mul (by positivity : 0 ≤ Projection.growth P.c P.G j.degree * 2),
      ENNReal.ofReal_mul hg.le,ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (live_cost P.cp hε hε' N.lo_pos A.S.estimates.1 A.c_bound j) zero_le) zero_le
  · rw [Anchored.star_eq]
    have h₁ := atom_cost (hσ := A.S.rg.hσ) (y := y) (j := j) (z := z) (g := a)
      (m := b) (v := v) P.L 0 A.S.rg.t none
    refine (h₁.trans (mul_le_mul_of_nonneg_left ht zero_le)).trans ?_
    rw [card_singleton,pow_one,vectorT,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (P.L:ℝ)^5),
      ENNReal.ofReal_mul hb'.le,ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (reference_cost P.L1.le hε' A.c_bound j) zero_le) zero_le

include H he hy hz in
theorem Critical.wick_input (k : ℕ) :
    ∃ w : A.V y, w.val = wickData A g m k y z j ∧
      ε * Anchored.size w ≤ vectorH P j ∧ Anchored.starNorm w ≤ vectorT P := by
  have hs := (A.local_est.stability {y} 0 (by simpa using hy) (blockRegion {y}) (region_meas _)
    (Set.Subset.refl _) _ _ (H.couplings he k)).1
  rw [potential_full] at hs
  exact stable_atom j hy hz A _ _ hs

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
