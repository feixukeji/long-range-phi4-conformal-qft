import ConformalQFT.RadialGapChannels

/-! Uniform decay for exponential tests in either channel of the
reference law. Both cutoff depths go to infinity at fixed separation. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r b : ℕ}
    {f : ConformalQFT.Test} {u : Fin r → ConformalQFT.Test} {δ R M K : ℝ}
local notation "Δ" => scalingDimension ε

lemma Channel.integral (c : Channel) (hf : Initial.BoundedTest R M f) {G : ConformalQFT.Test → ℝ}
    {Y : (Fin r → R3) → ConformalQFT.Test → ℝ}
    (h : ∀ p, Initial.BoundedTest R M p →
      Integrable (fun x => weight u x * Y x p) ∧ G p = ∫ x, weight u x * Y x p) :
    Integrable (fun x => weight u x * c.probe f (Y x)) ∧
      c.probe f G = ∫ x, weight u x * c.probe f (Y x) := by
  cases c with
  | scalar =>
    have hz := bounded_zero R hf.2.1
    simp only [probe,mul_sub]
    exact ⟨(h _ hf).1.sub (h _ hz).1,by rw [(h _ hf).2,(h _ hz).2,integral_sub (h _ hf).1 (h _ hz).1]⟩
  | spin j _ =>
    let L := fun (p : ConformalQFT.Test) x => weight u x * ((Y x p + Y x (-p))/2)
    have he (p) (hp : Initial.BoundedTest R M p) :
        Integrable (L p) ∧ (G p + G (-p))/2 = ∫ x, L p x := by
      obtain ⟨hi,ha⟩ := h p hp
      obtain ⟨hi',ha'⟩ := h _ (signed_bounded hp)
      simp only [L,← mul_div_assoc,mul_add,ha,ha']
      exact ⟨(hi.add hi').div_const _, by rw [integral_div,integral_add hi hi']⟩
    obtain ⟨h₁,e₁⟩ := he f hf
    obtain ⟨h₂,e₂⟩ := he _ (bounded_mirror hf 0)
    obtain ⟨h₃,e₃⟩ := he _ (bounded_mirror hf j)
    obtain ⟨h₄,e₄⟩ := he _ (bounded_mirror (bounded_mirror hf j) 0)
    simp only [probe,diff,mul_sub,e₁,e₂,e₃,e₄]
    exact ⟨(h₁.sub h₂).sub (h₃.sub h₄),by
      rw [← integral_sub' h₁ h₂,← integral_sub' h₃ h₄,← integral_sub (h₁.sub h₂) (h₃.sub h₄)]; rfl⟩

theorem normalized_decay (d : Limit.PointCase F U ν) (V : Point.Paths F K)
    (hδ : 0 < δ) (hr : 0 < r) (hu : Window δ u) (c : Channel) (R M : ℝ) :
    ∃ H ≥ (0:ℝ), ∀ k : ℕ, ∀ f, Initial.BoundedTest R M f →
      |c.probe f (normalized ν (scaledTests Δ ((k+1:ℕ)*Real.log P.L) u))| ≤
        H * Real.exp (-(k*Real.log P.L)*c.exponent Δ) := by
  obtain ⟨b,hb⟩ := exists_nat_ge (R+2)
  let Q := |uniformCost D U C ε R M K δ b r|
  have hQ : 0 ≤ Q := abs_nonneg _
  let W := ∫ x, |weight u x|
  have hW : 0 ≤ W := integral_nonneg fun _ => abs_nonneg _
  refine ⟨W*Q,mul_nonneg hW hQ,fun k f hf => ?_⟩
  let h := d.data.moments
  have := h.probAt
  have := h.prob
  let a := scaledTests Δ ((k+1:ℕ)*Real.log P.L) u
  have ha : Compact a := hu.1.scale _ _
  have ht : Tendsto (fun n : ℕ => (n+(k+1),n)) atTop atTop :=
    tendsto_atTop.2 fun y => by
      filter_upwards [eventually_ge_atTop y.1,eventually_ge_atTop y.2] with n hn hn'
      exact ⟨hn.trans (Nat.le_add_right ..),hn'⟩
  have ht' (p) (hp : Initial.BoundedTest R M p) :
      Tendsto (fun n => normalized (d.data.vol (n+(k+1)) n) a p) atTop (𝓝 (normalized ν a p)) :=
    (normalized_limit h.limit h.weak ha hp.compact).comp ht
  have hs : Tendsto (fun n : ℕ => δ * (P.L:ℝ)^n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt P.L1).const_mul_atTop hδ
  refine le_of_tendsto (c.tendsto (G := fun n => normalized (d.data.vol (n+(k+1)) n) a)
    hf ht').abs ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 4)] with n hn
  have hv := c.integral (u := u) (Y := fun x => localPoint d.data n (k+1) n x)
    (G := normalized (d.data.vol (n+(k+1)) n) a) hf (fun p hp =>
      volume_integral d V hδ hr n (k+1) n hn hu hp.compact)
  rw [hv.2,← Real.norm_eq_abs]
  let E := Real.exp (-(k*Real.log P.L)*c.exponent Δ)
  refine (norm_integral_le_of_norm_le ((weight_int u).abs.mul_const (Q*E))
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul]
    by_cases hx : weight u x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left ((local_decay d V hδ hr n k n hn (hu.2 x hx) hf hb c).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) (abs_nonneg _)
  rw [integral_mul_const,← mul_assoc]

lemma refl_invariant (d : Limit.PointCase F U ν) (i : Fin 3) :
    Point.Invariant ν (reflTest i) := by
  have h := d.data.isLimit
  have := d.data.moments.prob
  exact Point.orthogonal (Point.translation P.odd.pos d.positive h)
    (d.ward d.blockIdentity).2 d.data.moments.lapBound (Point.reflection P.odd.pos d.positive h) _

lemma flip_mixed (hi : Point.Invariant ν Point.flipTest) (hr : Even r)
    (u : Fin r → ConformalQFT.Test) (f : ConformalQFT.Test) :
    Radial.mixed ν u (-f) = Radial.mixed ν u f := by
  have hm : Measurable (fun φ => poly u φ * Real.exp (φ f)) :=
    ((continuous_poly _).mul (FieldBorel.cont_ev _).rexp).measurable
  unfold Radial.mixed
  conv_rhs => rw [← (show ν.map (Point.act Point.flipTest) = ν from hi),
    integral_map (Point.act_meas _).aemeasurable hm.aestronglyMeasurable]
  simp only [poly,Point.flip_apply,prod_neg,card_univ,Fintype.card_fin,hr.neg_one_pow,one_mul,map_neg]

def centeredExp (ν : Law) (u : Fin r → ConformalQFT.Test) (f : ConformalQFT.Test) :=
  Radial.mixed ν u f - (∫ φ, poly u φ ∂ν) * Abstract.lap ν f

def Channel.moment (c : Channel) (ν : Law) (u : Fin r → ConformalQFT.Test) (f : ConformalQFT.Test) :=
  match c with
  | .scalar => centeredExp ν u f
  | .spin j _ => diff j f (Radial.mixed ν u)

def Channel.allowed (c : Channel) (r : ℕ) := match c with
  | .scalar => True
  | .spin .. => Even r

lemma moment_eq (d : Limit.PointCase F U ν) (c : Channel) (hc : c.allowed r)
    (u : Fin r → ConformalQFT.Test) (hf : HasCompactSupport f) :
    c.moment ν u f = c.probe f (normalized ν u) * Abstract.lap ν f := by
  have := d.data.moments.prob
  have hn : Abstract.lap ν f ≠ 0 := (integral_exp_pos (d.data.moments.exp _ hf)).ne'
  cases c with
  | scalar =>
    rw [Channel.moment,Channel.probe,mixed_zero,centeredExp,normalized,sub_mul,div_mul_cancel₀ _ hn]
  | spin j hj =>
    have he (p : ConformalQFT.Test) : Abstract.lap ν (-p) = Abstract.lap ν p := d.even.lap_eq p
    have hm (i) (p : ConformalQFT.Test) :
        Abstract.lap ν (reflTest i p) = Abstract.lap ν p := (refl_invariant d i).lap_eq p
    simp only [Channel.moment,Channel.probe,diff,normalized,he,hm,flip_mixed d.even hc]
    field_simp
    ring

theorem exponential_decay (d : Limit.PointCase F U ν) (V : Point.Paths F K)
    (hδ : 0 < δ) (hr : 0 < r) (hu : Window δ u) (c : Channel) (hc : c.allowed r)
    (R M : ℝ) (hM : 0 ≤ M) :
    ∃ H ≥ (0:ℝ), ∀ k : ℕ, ∀ f, Initial.BoundedTest R M f →
      |c.moment ν (scaledTests Δ ((k+1:ℕ)*Real.log P.L) u) f| ≤
        H * Real.exp (-(k*Real.log P.L)*c.exponent Δ) := by
  obtain ⟨H,hH,hh⟩ := normalized_decay d V hδ hr hu c R M
  obtain ⟨J,hJ,hb⟩ := d.data.moments.bounds R M hM
  refine ⟨H*J,by positivity,fun k f hf => ?_⟩
  obtain ⟨h₁,h₂⟩ := (hb f hf).1
  rw [moment_eq d c hc _ hf.compact,abs_mul,abs_of_pos (zero_lt_one.trans_le h₁),mul_right_comm H]
  exact mul_le_mul (hh k _ hf) h₂ (zero_le_one.trans h₁) (by positivity)

end
end ConformalQFT.Radial.Mark
