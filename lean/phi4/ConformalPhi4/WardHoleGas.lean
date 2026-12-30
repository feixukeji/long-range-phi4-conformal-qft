import ConformalPhi4.WardHoleMass
import ConformalPhi4.Volume.EndGas

/-! Uniform finite box control on the same autonomous trajectory.
At zero the density and every polymer value are real. -/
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

def Small (P : Plan N) (ε : ℝ) : Prop :=
  P.A*ε ≤ 1 ∧ unitStar P ε ≤ 1/4 ∧ vacuumBudget P*ε + 6*unitStar P ε ≤ Real.log 2/2

theorem small_eventually (P : Plan N) : ∀ᶠ ε in 𝓝[>] 0, Small P ε := by
  have h : Continuous (unitStar P) := by unfold unitStar; fun_prop
  have h' : Continuous (fun ε => vacuumBudget P*ε + 6*unitStar P ε) := by unfold unitStar; fun_prop
  have h₁ : unitStar P 0 < 1/4 := by norm_num [unitStar]
  have h₂ : vacuumBudget P*0 + 6*unitStar P 0 < Real.log 2/2 := by
    simpa [unitStar] using half_pos (Real.log_pos (one_lt_two : (1:ℝ) < 2))
  filter_upwards [vacuum_small P,
    mem_nhdsWithin_of_mem_nhds (h.continuousAt.preimage_mem_nhds (ge_mem_nhds h₁)),
    mem_nhdsWithin_of_mem_nhds (h'.continuousAt.preimage_mem_nhds (ge_mem_nhds h₂))] with ε h₀ hu hv
  exact ⟨h₀.1,hu,hv⟩

def site (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) :=
  (densityZero (A.input g m k).g (A.input g m k).m ((A.J.D.C:E3 → ℝ) 0)).re

def poly (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (X : Finset Blk) :=
  (A.bulkInput g m k X 0).re

lemma site_cast (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : Blk) :
    (site A g m k : ℂ) = potentialAt A g m k {x} 0 := by
  have hi := A.input_real g m k
  have hr := Complex.conj_eq_iff_re.mp (potential_real (Complex.conj_eq_iff_im.mpr hi.1)
    (Complex.conj_eq_iff_im.mpr hi.2.1) Set.univ ((A.J.D.C:E3 → ℝ) 0)
    (0 : BMS.Field A.S.rg.σ A.S.rg.hσ {x}))
  simp only [potential_zero,card_singleton,Nat.cast_one,one_mul] at hr
  rw [potentialAt,potential_zero,card_singleton,Nat.cast_one,one_mul]
  exact hr

include H in
lemma poly_cast (k : ℕ) (X : Finset Blk) : (poly A g m k X : ℂ) = A.bulkInput g m k X 0 :=
  Complex.conj_eq_iff_re.mp (stepInput_real (A.input_real g m k) (H.adm k).support _ X 0)

include H in
lemma poly_off (k : ℕ) (X : Finset Blk) (hx : ¬ Conn (Tch P.L) X) : poly A g m k X = 0 := by
  have hs : SupportedOnPolymers P.L 0 (A.bulkInput g m k) := stepInputK_supported _ (H.adm k).support
  rw [poly,hs X (fun h => hx h.1),Complex.zero_re]

variable (hε : Small P ε)
include H hε in
lemma site_cost (k : ℕ) : |site A g m k| ≤ vacuumBudget P * ε := by
  have ht : |(A.J.D.C:E3 → ℝ) 0| ≤ N.K₁ := by
    have h := (A.J.D.shortDistance 0 (zeroIndex 2).property 0 (by simp [euclideanLength])).1
    rw [pa_zero] at h; exact h
  have ha := P.Ap
  have hk := N.kp
  refine (Complex.abs_re_le_norm _).trans
    ((density_bound (H.couplings hε.1 k) ha A.S.pos (A.S.range.2.trans hε.1) ht).trans ?_)
  rw [vacuumBudget,mul_assoc]
  exact mul_le_mul_of_nonneg_left A.S.range.2 (by positivity)

lemma star_nonneg (P : Plan N) (ε : ℝ) : 0 ≤ unitStar P ε := by
  have := P.Ap
  have := P.Cp
  unfold unitStar; positivity

include H hε in
theorem end_gas (k : ℕ) (hΛ : Level Λ) :
    EndGas (Tch P.L) Λ (fun _ => site A g m k) (poly A g m k)
      (vacuumBudget P*ε) (unitStar P ε) := by
  have hs := site_cost H hε k
  have hp := star_nonneg P ε
  refine ⟨⟨tch_refl P.odd.pos,fun _ _ => tch_symm,uniform_degree P.odd.pos hΛ,fun _ =>
    Jet.d2at_const _ _,fun Y _ => ?_,fun x hx => ?_,hε.2.1,by norm_num⟩,fun _ _ => hs,
    poly_off H k,hp,hε.2.2⟩
  · rw [Jet.J_const,Complex.norm_real,Real.norm_eq_abs]
  have hb : polymerNorm P.L 0 0 (fun Y => ENNReal.ofReal |poly A g m k Y|) ≤
      ENNReal.ofReal (unitStar P ε) := by
    refine (polymerNorm_mono_poly (v := fun Y => zeroFieldNorm A.S.rg.t (A.bulkInput g m k Y))
      (fun Y _ => (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans
        (value_le_zero _ _))).trans (H.unit_rates hε.1 k).2
  refine le_trans ?_ (finite_pinned hp hb hΛ (poly_off H k) hx)
  refine sum_le_sum fun Y _ => ?_
  have hh := hε.2.2
  have hv : site A g m k ≤ Real.log 2 := (le_abs_self _).trans
    (hs.trans (by linarith [Real.log_pos one_lt_two]))
  have hprod : |∏ _i ∈ Y, Real.exp (site A g m k)| ≤ 2^Y.card := by
    rw [abs_of_pos (prod_pos (fun _ _ => Real.exp_pos _)),prod_const]
    exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.exp_le_exp.mpr hv).trans_eq
      (Real.exp_log zero_lt_two)) _
  rw [Volume.activity,abs_mul,mul_left_comm,mul_comm _ |poly A g m k Y|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (4096 * 2^27:ℝ)^Y.card)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((show (4096:ℝ) * 2^27 * 2 ≤ 65536^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) P.large _)) _

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
