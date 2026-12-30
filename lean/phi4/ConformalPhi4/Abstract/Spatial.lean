import ConformalPhi4.Abstract.Response
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Finset

variable {L p r K s q : ℝ}

/-- A global exponential envelope without integer rounding at the contact scale. -/
theorem reach_power (hL : 1 < L) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 ≤ R → ∀ i : ℕ,
      reach L R i ≤ C * (L^p)^i * (1+R)^(-p) := by
  have hl := zero_lt_one.trans hL
  let b := Real.log 2 / (8*L)
  have hb : 0 < b := div_pos (Real.log_pos (by norm_num)) (by positivity)
  refine ⟨(p/b)^p * Real.exp b,by positivity,fun R hR i => ?_⟩
  have h1 : 0 < 1+R := by positivity
  have h2 : 0 < L^i := by positivity
  let y := (1+R) / L^i
  have hy : 0 < y := div_pos h1 h2
  have hry : y ≤ 1+R/L^i := by
    unfold y
    rw [add_div]
    exact add_le_add (div_le_self zero_le_one (one_le_pow₀ hL.le)) le_rfl
  have hx : y^p * reach L R i ≤ (p/b)^p * Real.exp b := by
    rw [reach,Real.rpow_def_of_pos hy,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.rpow_def_of_pos (div_pos hp hb),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have H := Real.log_le_sub_one_of_pos (div_pos hy (div_pos hp hb))
    rw [Real.log_div hy.ne' (div_pos hp hb).ne'] at H
    have H' := mul_le_mul_of_nonneg_right H hp.le
    rw [sub_mul (y/(p/b)) 1,show y/(p/b)*p = y*b by field_simp] at H'
    have eq : Real.log 2 * (-(R / L^i) / (8 * L)) = -b * (R/L^i) := by
      unfold b; ring
    rw [eq]
    linarith only [H',mul_le_mul_of_nonneg_left hry hb.le,hp]
  rw [Real.rpow_neg h1.le,← Real.rpow_mul_natCast hl.le,mul_comm p,
    Real.rpow_natCast_mul hl.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  unfold y at hx
  rw [Real.div_rpow h1.le h2.le,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hx
  rwa [mul_comm (reach L R i)]

theorem spatial_sum (hL : 1 < L) (hp : 0 < p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hgap : q*r*L^p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 ≤ R → ∀ m : ℕ,
      (∑ i ∈ range (m+1), q^i * reach L R i * r^i) ≤ C * (1+R)^(-p) := by
  obtain ⟨A,hA,H⟩ := reach_power hL hp
  have hl := zero_lt_one.trans hL
  have hn : 0 ≤ q*r*L^p := by positivity
  have hg := hasSum_geometric_of_lt_one hn hgap
  refine ⟨A * (1-q*r*L^p)⁻¹, mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hgap.le)),
    fun R hR m => ?_⟩
  have ht := (hg.summable.sum_le_tsum (range (m+1)) (fun i _ => pow_nonneg hn i)).trans_eq hg.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hA) (by positivity))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H R hR i)
    (pow_nonneg hq i)) (pow_nonneg hr i)).trans_eq ?_
  rw [mul_pow,mul_pow]; ring

theorem special_gap {Δ : ℝ} (hL : 1 < L) {ε : ℝ} (he : 0 ≤ ε) :
    (1-ε)/L^3 * (rate L Δ * rate L Δ) * L^(3+2*Δ-3*η) < 1 := by
  have hl := zero_lt_one.trans hL
  calc
    _ ≤ 1/L^3 * (rate L Δ * rate L Δ) * L^(3+2*Δ-3*η) := by
      unfold rate; gcongr; linarith
    _ = L^(-η) := by
      unfold rate
      rw [one_div,← Real.rpow_natCast L 3,← Real.rpow_neg hl.le,
        ← Real.rpow_add hl,← Real.rpow_add hl,← Real.rpow_add hl]
      norm_num
      congr 1
      ring
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num [η])

theorem first_moment {F : R3 → ℝ} (hf : AEStronglyMeasurable F volume) {C : ℝ}
    (hp : 4 < p) (hF : ∀ x, |F x| ≤ C * (1+‖x‖)^(-p)) :
    Integrable (fun x => ‖x‖ * F x) := by
  have hint : Integrable (fun x : R3 => (1+‖x‖)^(-(p-1))) :=
    integrable_one_add_norm (by norm_num [R3]; linarith)
  apply (hint.const_mul C).mono' (measurable_id.norm.aestronglyMeasurable.mul hf)
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply,id_eq]
  rw [norm_mul,norm_norm,Real.norm_eq_abs]
  calc
    _ ≤ (1+‖x‖) * (C * (1+‖x‖)^(-p)) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (hF x) (abs_nonneg _)
        (by positivity)
    _ = C * ((1+‖x‖)^(-p) * (1+‖x‖)) := by ring
    _ = _ := by rw [← Real.rpow_add_one (by positivity : 1+‖x‖ ≠ 0)]; congr 2; ring

/-- Apply (5.4) with the nonscalar trajectory provided by Proposition 6.3. -/
theorem point_decay {ε Δ A : ℝ} (hL : 1 < L) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hp : 0 < 3+2*Δ-3*η) (hA : 0 ≤ A) (p0 : Budget K s (rate L Δ))
    {F : ℕ → ℕ → R3 → ℝ}
    (runs : ∀ N m x, ∃ c b e : ℕ → ℝ, Source K s (rate L Δ) c b e ∧
      |c 0| + b 0 ≤ K ∧ Nonempty (PairRun K s (rate L Δ) L ‖x‖ false m c b e
        (fun i => A * ((1-ε)/L^3)^(N+i)) (F N m x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N m x, |(L^3)^N * F N m x| ≤
      C * (1-ε)^N * (1+‖x‖)^(-(3+2*Δ-3*η)) := by
  have hl := zero_lt_one.trans hL
  have hq := sub_nonneg.mpr he'
  have hq' : 0 ≤ (1-ε)/L^3 := by positivity
  have hr := p0.rp
  let D := PairRun.fee K s (rate L Δ)
  have hd : 0 ≤ D := (mul_nonneg p0.kn (mul_nonneg (zero_le_one.trans p0.sz) p0.kn)).trans
    (PairRun.fee_lower p0).2
  have hk := p0.kn
  obtain ⟨C,hC,H⟩ := spatial_sum hL hp hq' (mul_nonneg hr.le hr.le) (special_gap hL he)
  refine ⟨K*(D+D)*A*C,by positivity,fun N m x => ?_⟩
  obtain ⟨c,b,e,h,h₀,⟨P⟩⟩ := runs N m x
  have hP := P.response_bound p0 h h₀ (by intro k; positivity)
  rw [abs_mul,abs_of_pos (by positivity : 0 < (L^3)^N)]
  refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
  have hu := mul_le_mul_of_nonneg_left (H ‖x‖ (norm_nonneg x) m)
    (show 0 ≤ K*(D+D)*A*(1-ε)^N by positivity)
  refine le_trans ?_ (hu.trans_eq (by ring))
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [pow_add,div_pow]
  simp only [responseRate,Bool.false_eq_true,if_false]
  unfold D
  exact le_of_eq (by field_simp)
end ConformalPhi4.Abstract
