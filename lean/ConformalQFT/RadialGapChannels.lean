import ConformalQFT.RadialGapSmeared

/-! The centered and the field-even reflection differences, first at
finite depth and then in the joint limit. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r b : ℕ}
    {f : ConformalQFT.Test} {u : Fin r → ConformalQFT.Test} {δ R M K : ℝ}
local notation "Δ" => scalingDimension ε

inductive Channel
  | scalar
  | spin (j : Fin 3) (hj : j ≠ 0)

def Channel.exponent (c : Channel) (d : ℝ) :=
  match c with
  | .scalar => d-1/50
  | .spin .. => 2*d+2-2/50

def Channel.probe (c : Channel) (f : ConformalQFT.Test) (G : ConformalQFT.Test → ℝ) :=
  match c with
  | .scalar => G f - G 0
  | .spin j _ => diff j f (fun w => (G w + G (-w))/2)

lemma Channel.tendsto (c : Channel) {ι : Type} {l : Filter ι}
    {G : ι → ConformalQFT.Test → ℝ} {H : ConformalQFT.Test → ℝ}
    (hf : Initial.BoundedTest R M f)
    (h : ∀ p, Initial.BoundedTest R M p → Tendsto (fun i => G i p) l (𝓝 (H p))) :
    Tendsto (fun i => c.probe f (G i)) l (𝓝 (c.probe f H)) := by
  cases c with
  | scalar =>
    have hz : Initial.BoundedTest R M 0 := by
      refine ⟨by simp,hf.2.1,fun a _ x => ?_⟩
      rw [show Initial.raw 0 = 0 from rfl,map_zero]
      simpa using hf.2.1
    exact (h f hf).sub (h 0 hz)
  | spin j _ =>
    have he (p) (hp : Initial.BoundedTest R M p) := ((h p hp).add (h _ (signed_bounded hp))).div_const 2
    exact ((he f hf).sub (he _ (bounded_mirror hf 0))).sub
      ((he _ (bounded_mirror hf j)).sub (he _ (bounded_mirror (bounded_mirror hf j) 0)))

lemma bounded_zero (R : ℝ) (hM : 0 ≤ M) : Initial.BoundedTest R M 0 := by
  refine ⟨by simp,hM,fun a _ x => ?_⟩
  rw [show Initial.raw 0 = 0 from rfl,map_zero]
  simpa using hM

lemma combined_even (F : Dynamics.Frame A g m C B) (v : A.RealV) :
    A.combined (A.realEven v).val ≤ Anchored.size v.val := by
  have he : Anchored.size (A.realEven v).val ≤ Anchored.size v.val := by
    rw [realEven_apply,Anchored.even_apply,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith [map_add_le_add Anchored.size v.val (Anchored.flip v.val),Anchored.flip_size_le v.val]
  refine max_le ((EndPoint.star_le F.small _).trans he) ?_
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (pow_le_one₀ A.S.small.range.1.le
    (A.S.small.range.2.trans (by norm_num)))).trans he

lemma as_exp (P : Plan N) (x : ℝ) (k : ℕ) :
    ((P.L:ℝ)^(-x))^k = Real.exp (-(k*Real.log P.L)*x) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans P.L1),← Real.exp_nat_mul]
  congr 1; ring

def uniformCost (D : DCutoff) (U : PairPlan P) (C e R M K δ : ℝ) (b r : ℕ) :=
  4 * (3 * charge D U C e R M (Limit.testMass R M) b *
    (2*C * (bareCost U C e K δ r / e^2)))

lemma local_decay (d : Limit.PointCase F U ν) (V : Point.Paths F K) (hδ : 0 < δ)
    (hr : 0 < r) (n k l : ℕ) (hn : 4 < δ * (P.L:ℝ)^n) {x : Fin r → R3} (hx : Inside δ x)
    (hf : Initial.BoundedTest R M f) (hb : R+2 ≤ (b:ℝ)) (c : Channel) :
    |c.probe f (localPoint d.data n (k+1) l x)| ≤
      uniformCost D U C ε R M K δ b r * Real.exp (-(k*Real.log P.L)*c.exponent Δ) := by
  obtain ⟨v,hv,z,hz⟩ := local_formula d V hδ hr n (k+1) l hn hx
  let G := response A g m (n+k+1) l b (evolved F n v (k+1))
  have he {p} (hp : Initial.BoundedTest R M p) :
      localPoint d.data n (k+1) l x p = G p + z := (hz hp hb).limUnder_eq
  let Q := charge D U C ε R M (Limit.testMass R M) b
  let H := bareCost U C ε K δ r
  have hQ : 0 ≤ Q := charge_nn d _ _ _ _
  have hH : 0 < H := bareCost_pos V U δ r
  have hC := d.ctx.cp
  have hε := A.S.small.range.1
  have ht {p} (hp : Initial.BoundedTest R M p) : Volume.mass (p ∘ euclid) ≤ Limit.testMass R M :=
    (show Limit.BoundedTest R M p from hp).mass
  cases c with
  | scalar =>
    have h₀ := bounded_zero R hf.2.1
    have hd {p} (hp : Initial.BoundedTest R M p) :
        |G p| ≤ 3*Q * (2*C * (Abstract.rate P.L Δ ^ k * H)) := by
      have hρ : 0 < Abstract.rate P.L Δ := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
      exact (read_evolved d hp hb (ht hp) n k l v).trans (by
        unfold Q H
        have := charge_nn d R M (Limit.testMass R M) b
        gcongr)
    rw [Channel.probe,he hf,he h₀,add_sub_add_right_eq_sub,Channel.exponent,← as_exp]
    have ht' : H ≤ H/ε^2 := (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right hH.le (pow_le_one₀ hε.le (A.S.small.range.2.trans (by norm_num))))
    have hpow : Abstract.rate P.L Δ = (P.L:ℝ)^(-(Δ-1/50)) := by
      rw [Abstract.rate,Abstract.η,neg_sub]; congr 1; ring
    refine (abs_sub ..).trans ((add_le_add (hd hf) (hd h₀)).trans ?_)
    rw [hpow]
    change _ ≤ 4 * (3 * Q * (2*C * (H/ε^2))) * _
    have h₁ : 0 < ((P.L:ℝ)^(-(Δ-1/50)))^k :=
      pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _) _
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num : (2:ℝ) ≤ 4)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (by positivity)) (by positivity))
        (by positivity) (by positivity)) h₁.le)
  | spin j hj =>
    have hs {p} (hp : Initial.BoundedTest R M p) :
        (localPoint d.data n (k+1) l x p + localPoint d.data n (k+1) l x (-p))/2 =
        response A g m (n+k+1) l b (evolved F n (A.realEven v) (k+1)) p + z := by
      rw [he hp,he (signed_bounded hp),evolved_even,← read_symm d hp hb]
      unfold G
      ring
    rw [Channel.probe,diff,hs hf,hs (bounded_mirror hf 0),hs (bounded_mirror hf j),
      hs (bounded_mirror (bounded_mirror hf j) 0),add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
      Channel.exponent,← as_exp]
    have hu := read_even d hf hb (ht hf) hj n k l (A.realEven v) (NoiseMap.parity_even v.val)
    have h₁ : A.combined (A.realEven v).val ≤ H := (combined_even F v).trans hv
    have h₂ := factor_pos P ε
    refine hu.trans (le_trans (b := 4 * (3 * Q * (2*C * ((evenFactor P ε ^ k * H)/ε^2)))) ?_ ?_)
    · unfold Q
      have := charge_nn d R M (Limit.testMass R M) b
      gcongr
    have hpow : evenFactor P ε = (P.L:ℝ)^(-(2*Δ+2-2/50)) := by
      unfold evenFactor Abstract.η; congr 1; ring
    rw [hpow]
    change _ ≤ 4 * (3 * Q * (2*C * (H/ε^2))) * _
    exact le_of_eq (by ring)

end
end ConformalQFT.Radial.Mark
