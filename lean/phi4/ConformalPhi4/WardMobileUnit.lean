import ConformalPhi4.WardMobileChange

/-! Uniform bound for the source perturbation on a region of at most
eight blocks. The complete region is kept in the support condition. -/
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

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open BMS.Joint Source FluctuationLaw
variable {S : SourcePlan P} (hs : S.Ready D ε)
  {j : E3 → ℝ} {t : ℝ} (hj : Ward1.BC j) (ht : mass j ≤ t)
  (hy : y.lev = 0) {X : Finset Blk} (hX : IsPoly P.L 0 X)
  {v : A.V y} (hv : AtMark A 0 X v.val)
open Anchored

def mobileCap (P : Plan N) := max 1 (Fill.unitPrice (Fill.base P.L 1) 1 8)

lemma mobile_one (P : Plan N) : 1 ≤ mobileCap P := le_max_left _ _

include F hX in
theorem mobile_spare (hb : D.BulkSpare P 10 ε) (h₈ : X.card ≤ 8) (k : ℕ)
    (he : v.val = unitMark A g m k X) : Spare v (mobileCap P) := by
  have h : 1 ≤ Fill.base P.L 1 := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) zero_le_one) (one_le_pow₀ P.L1.le)
  exact (F.critical.region_spare F.ready hX hb k he).mono
    ((Fill.price_mono h zero_le_one h₈).trans (le_max_right _ _))

include F hX in
theorem mobile_unit (hb : D.BulkSpare P 10 ε) (h₈ : X.card ≤ 8) (hx : y ∈ X) (k : ℕ) :
    ∃ u : RealAt A y, u.val.val = unitMark A g m k X ∧ AtMark A 0 X u.val.val ∧
      Anchored.even u.val = u.val ∧ Spare u.val (mobileCap P) := by
  obtain ⟨ha,hr,hf,hz⟩ := Initial.unit_bound F.critical F.small.1.1 F.units k hX
  let u : A.V y := ⟨_,ha.1,fun Y hn => ha.2.1 Y (fun h => hn (h hx)),ha.2.2,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz⟩
  refine ⟨⟨u,hr⟩,rfl,ha,?_,F.mobile_spare hX hb h₈ k (v := u) rfl⟩
  obtain ⟨W,hW⟩ := F.critical.represents k
  exact F.critical.unit_even hW (u := u) (unit_eq (K := W) hW X)

lemma mobile_numeric {b F K t s a x : ℝ} (hb : 0 ≤ b) (hF : 0 ≤ F)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hc : t ≤ F*s) (hx : 0 ≤ x)
    (hu : b*F*mobileCap P ≤ K) (hv : b*F^2*mobileCap P ≤ K) :
    b*t*(|a| * mobileCap P+x) ≤ K*s*(|a|+x) ∧
    b*t*x + b*t^2*(|a| * mobileCap P) ≤ K*(s*x+s^2* |a|) := by
  have hl := mobile_one P
  have h₀ := zero_le_one.trans hl
  have h₁ := (le_mul_of_one_le_right (mul_nonneg hb hF) hl).trans hu
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb) hx
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb)
      (mul_nonneg (abs_nonneg a) h₀)
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hu (mul_nonneg hs (abs_nonneg a)),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hs hx)]
  · have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hc 2) hb)
      (mul_nonneg (abs_nonneg a) h₀)
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg s) (abs_nonneg a)),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hs hx)]


def mobilePrice (P : Plan N) (b t : ℝ) :=
  max (movingPrice P) (max (b*t*mobileCap P) (b*t^2*mobileCap P))

lemma MobileChange.inject {b : ℝ} (Q : MobileChange A g m k y j b) (hb : 0 ≤ b)
    (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) (hc : mass j ≤ t*s) (hk : mobilePrice P b t ≤ K)
    {u : A.V y} (he : Anchored.even u = u) (hu : Anchored.size u ≤ mobileCap P)
    (c : ℝ) (w : A.V y) :
    Spare (Q.map (c • u + w)) (K*s*(|c|+Anchored.size w)) ∧
    Spare (A := A) (Anchored.even (Q.map (c • u + w))) (K*(s*Anchored.size w+s^2*|c|)) := by
  have hn : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hk).2
  obtain ⟨h₃,h₄⟩ := mobile_numeric (a := c) hb ht hn hs hc (apply_nonneg Anchored.size w) h₁ h₂
  have hv : Anchored.size (c • u) ≤ |c| * mobileCap P := by
    rw [map_smul_eq_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  constructor
  · exact (Q.bound _).mono ((mul_le_mul_of_nonneg_left
      ((map_add_le_add _ _ _).trans (add_le_add hv le_rfl)) (by positivity)).trans h₃)
  rw [map_add,map_add,add_comm]
  exact ((Q.bound w).even.add (Q.even_bound _ (by rw [map_smul,he]))).mono
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity))).trans h₄)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
