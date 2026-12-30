import ConformalPhi4.WardHoleTerminal
import ConformalPhi4.WardPairOperator

/-! Real bilinear terminal forms, their contact correction, and
the connected estimate on the two actual anchored spaces. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable (hx : x.lev = 0) (hy : y.lev = 0)
variable (hm : ModeReady P ε)

abbrev RealAt (A : D.Dynamics P ε) (x : Blk) := ↥(A.realSpace x)

def readReal (g m : ℝ) (k : ℕ) (u : RealAt A x) :=
  (terminal A g m k u.val.val).re

def restrictReal (A : D.Dynamics P ε) (y : Blk) (B : Finset Blk) :
    Module.End ℝ (RealAt A y) :=
  ((mask A y B).comp (A.realSpace y).subtype).codRestrict _ fun v =>
    mask_real B v.property

def next (H : A.Critical g m) (hε : Small P ε) (hl : Limits A g m)
    (hx : x.lev = 0) (hy : y.lev = 0) (k : ℕ) :
    RealAt A x →ₗ[ℝ] RealAt A y →ₗ[ℝ] ℝ :=
  let f := pairMap H hε hl hx hy k
  LinearMap.mk₂ ℝ (fun u v => (f u.val v.val).re)
    (by intro u u' v; simp only [Submodule.coe_add,map_add,LinearMap.add_apply,Complex.add_re])
    (by intro a u v; simp only [Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply,
      Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul])
    (by intro u v v'; simp only [Submodule.coe_add,map_add,Complex.add_re])
    (by intro a u v; simp only [Submodule.coe_smul_of_tower,map_smul,Complex.real_smul,
      Complex.re_ofReal_mul,smul_eq_mul])

include H hl in
lemma read_cast (k : ℕ) (u : RealAt A x) :
    (readReal g m k u : ℂ) = terminal A g m k u.val.val := by
  apply Complex.conj_eq_iff_re.mp
  rw [terminal,terminalSum,Complex.conj_tsum]
  refine tsum_congr fun X => ?_
  by_cases hn : u.val.val X 0 = 0
  · rw [hn,zero_mul,map_zero]
  rw [map_mul,show conj (u.val.val X 0) = _ from u.property X 0,
    hole_real H hl k (anchored_zero u.val hn).1.2]

include hm in
lemma star_le (u : A.V x) : Anchored.starNorm u ≤ Anchored.size u := by
  apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg Anchored.size _)).mp
  rw [Anchored.star_eq,Anchored.size_eq]
  exact (le_max_left _ _).trans (PairPlan.mixed_le (A := A) hm u.val)

include H hε hl hx hy hm in
theorem next_connected (k : ℕ) (hd : d = 0 ∨ BlockGap {x} {y} d) (u : RealAt A x) (v : RealAt A y) :
    |next H hε hl hx hy k u v - readReal g m k u * readReal g m k v| ≤
      4 * (2:ℝ)^(-d/2) * Anchored.size u.val * Anchored.size v.val := by
  have h := connected H hε hl hx hy k hd u.val v.val
  rw [← read_cast H hl k u,← read_cast H hl k v] at h
  have h' := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm (readReal g m k v)] at h'
  exact h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (star_le hm _) (by positivity))
    (star_le hm _) (apply_nonneg _ _) (mul_nonneg (by positivity) (apply_nonneg _ _)))

include H hε hl hx hy in
theorem next_unit (k : ℕ) (u : RealAt A x) (hu : u.val.val = unitMark A g m k {x})
    (v : RealAt A y) :
    next H hε hl hx hy k u v = readReal g m k v - readReal g m k (restrictReal A y {x} v) := by
  change (separate A g m k u.val v.val).re = _
  rw [unit_merge H hε hl hx hy k (by simpa [Level] using hx) hu,Complex.sub_re]
  rfl

include H hε hl hy hm in
theorem read_restrict (k : ℕ) (B₀ : Finset Blk) (hb : Level B₀)
    (hd : d = 0 ∨ BlockGap B₀ {y} d) (v : RealAt A y) :
    |readReal g m k (restrictReal A y B₀ v)| ≤ (2:ℝ)^(-d/2) * Anchored.size v.val :=
  (Complex.abs_re_le_norm _).trans ((mask_value B₀ (bound H hε hl k) hb hy hd v.val).trans
    (mul_le_mul_of_nonneg_left (star_le hm _) (by positivity)))

include H hε hl hx hy in
theorem next_touch (k : ℕ) (ht : Tch P.L x y) : next H hε hl hx hy k = 0 := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change (separate A g m k u.val v.val).re = 0
  rw [pair_touch _ _ _ ht,Complex.zero_re]

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
