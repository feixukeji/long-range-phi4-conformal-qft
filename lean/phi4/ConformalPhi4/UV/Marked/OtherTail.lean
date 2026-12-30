import ConformalPhi4.UV.Marked.LocalGas
import ConformalPhi4.Limit.TwoHoles

open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}
variable {n j r s d : ℕ} {u v : ℕ → Sm}
open BMS.Layers Polymer Extraction Ins
variable {B Y : Finset Blk}

lemma reference_size (h : IsPoly P.L 0 X) (hb : blocks r ⊆ X) (hs : 2*d ≤ s)
    (hx : X ∉ (blocks s).powerset) : d ≤ X.card := by
  by_contra! hn
  have hz : Volume.block 0 0 ∈ X := hb (mem_blocks.mpr fun i => by simp)
  apply hx
  refine mem_powerset.mpr fun x he => ?_
  rw [show x = Volume.block 0 x.pos from Blk.ext (h.2 x he) rfl]
  refine mem_blocks.mpr fun i => ?_
  have hu := polymer_diameter P.odd.pos h he hz i
  simp only [Volume.block,Pi.zero_apply,Int.cast_zero,sub_zero] at hu
  have : |x.pos i| ≤ 2 * (X.card:ℤ) := by exact_mod_cast hu
  omega

lemma tail_tsum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    (hb : Summable b) (ha : ∀ i, ‖a i‖ ≤ b i)
    {t : ℝ} (ht : 0 ≤ t) (hn : ∀ i ∉ S, ‖a i‖ ≤ t * b i) :
    ‖∑' i, a i‖ ≤ ∑' i, b i ∧
      ‖(∑' i, a i) - ∑ i ∈ S, a i‖ ≤ t * ∑' i, b i := by
  let c := fun i => if i ∈ S then a i else 0
  have hc : HasSum c (∑ i ∈ S, c i) := hasSum_sum_of_ne_finset_zero (s := S) (f := c) fun i hi => if_neg hi
  have hu := hb.of_norm_bounded ha
  have he : ∑ i ∈ S, a i = ∑' i, c i :=
    (sum_congr rfl fun i hi => (if_pos hi).symm).trans hc.tsum_eq.symm
  refine ⟨(norm_tsum_le_tsum_norm hu.norm).trans (hu.norm.tsum_le_tsum ha hb),?_⟩
  rw [he,← hu.tsum_sub hc.summable,← tsum_mul_left]
  have hd := (hu.sub hc.summable).norm
  refine (norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_tsum ?_ (hb.mul_left _))
  intro i
  by_cases hi : i ∈ S
  · simp only [c,if_pos hi,sub_self,norm_zero]
    exact mul_nonneg ht ((norm_nonneg _).trans (ha i))
  simp only [c,if_neg hi,sub_zero]
  exact hn i hi

def refFactor (A : D.Dynamics P e) (g μ : ℝ) (f : Test) (r n : ℕ) :=
  (Limit.terminal A g μ n (Limit.run A g μ n (blocks r) f (Limit.offset A n f) 0)).re

def refSum (A : D.Dynamics P e) (g μ : ℝ) (f : Test) (r s n : ℕ) :=
  ∑ X ∈ (blocks s).powerset, otherUnit A g μ f r n X * Volume.rInfinite A g μ n X

theorem reference_tail (h : Pair O A g μ) (room : Volume.TerminalRoom A)
    (hs : P.starCost * e^(9/4:ℝ) ≤ 1)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (hd : 2*d ≤ s) (n : ℕ) :
    |refFactor A g μ f r n| ≤ initialCost A M r ∧
    |refFactor A g μ f r n - refSum A g μ f r s n| ≤ (1/2:ℝ)^d * initialCost A M r := by
  obtain ⟨k,hk,hi,hv⟩ := shifted_unit h.crit h.unit hs n hf hr
  let w := Volume.values k
  have hw : Volume.AtMark A 0 (blocks r) w := hi.2.1
  have hni : 0 ≤ initialCost A M r := by unfold initialCost Limit.shiftCost Limit.unitCost; positivity
  obtain ⟨hu,hT⟩ := pinned_eight hi.1 hw hni ((star_le_large A hs _ _).trans hv)
  let a := fun X => w X 0 * Limit.hole A g μ n X
  let b := fun X : Finset Blk => 8^X.card * ‖w X 0‖
  have ha (X) : ‖a X‖ ≤ (1/2:ℝ)^X.card * b X := by
    by_cases hx : IsPoly P.L 0 X
    swap
    · simp [a,b,hw.1 X hx]
    obtain ⟨hp,hb,_⟩ := Volume.infinite_bounds room h.crit n hx.2
    unfold a b
    rw [norm_mul,Volume.hole_eq room h.crit n hx.2,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      mul_comm,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (hb.trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) (norm_nonneg _)
  have hb (X) : 0 ≤ b X := by unfold b; positivity
  have hh := tail_tsum (blocks s).powerset a b hu
    (fun X => (ha X).trans (mul_le_of_le_one_left (hb X)
      (pow_le_one₀ (by norm_num) (by norm_num)))) (by positivity : 0 ≤ (1/2:ℝ)^d)
    (fun X hx => by
      by_cases he : w X 0 = 0
      · simp [a,b,he]
      have hp : IsPoly P.L 0 X := by_contra fun hn => he (hw.1 X hn 0)
      have hB : blocks r ⊆ X := by_contra fun hn => he (hw.2.1 X hn 0)
      exact (ha X).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (reference_size (P := P) hp hB hd hx))
        (hb X)))
  have he : refFactor A g μ f r n = (∑' X, a X).re := by
    unfold a w
    rw [hk]
    rfl
  have he' : refSum A g μ f r s n = (∑ X ∈ (blocks s).powerset, a X).re := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun X hx => ?_
    have ht : w X 0 = (otherUnit A g μ f r n X:ℂ) := by
      unfold w
      rw [hk]; exact ref_unit h.crit h.pos f r n X
    unfold a
    rw [ht,Volume.hole_eq room h.crit n (fun x h₀ => blocks_layer s x (mem_powerset.mp hx h₀)),
      ← Complex.ofReal_mul,Complex.ofReal_re]
  rw [he,he',← Complex.sub_re]
  exact ⟨(Complex.abs_re_le_norm _).trans (hh.1.trans hT),
    (Complex.abs_re_le_norm _).trans (hh.2.trans (mul_le_mul_of_nonneg_left hT (by positivity)))⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
