import ConformalPhi4.Limit.Parity

/-! (4.4) 和固定有限步标量近似。常数与起始耦合及两个深度无关。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open Abstract (Budget)
set_option maxHeartbeats 1300000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ K R M : ℝ} {A : D.Dynamics P ε} {r : ℕ} {f : Test}

lemma eventually_even_rate (hK : 513*K < (P.L:ℝ)^Abstract.η) (b : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 513 * loss P.L K b ε (2*scalingDimension ε) ≤ decay P ε * s P ε := by
  filter_upwards [eventually_loss P.L1 (513*b) hK,self_mem_nhdsWithin] with ε he hε
  have hp : 0 < ε := hε
  unfold decay s Abstract.rate Abstract.shell
  rw [← Real.rpow_add (zero_lt_one.trans P.L1),
    show -scalingDimension ε+Abstract.η+ -scalingDimension ε = -(2*scalingDimension ε)+Abstract.η by ring]
  refine le_trans (le_of_eq ?_) (he _ (by unfold scalingDimension; linarith))
  unfold loss
  ring

variable (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
  (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))

include h hm hK hl hw hw'

theorem Input.source :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∃ J B : ℝ, Budget J (s P ε) (decay P ε) ∧ ∀ r : ℕ, R+2 ≤ (r:ℝ) →
      ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ n (f : Test), BoundedTest R M f →
        let a := Limit.scalar A g μ n r f
        ∃ d e : ℕ → ℝ, Abstract.Source J (s P ε) (decay P ε) a d e ∧
          |a 0| + d 0 ≤ 2 * (B^(r+1) * initialCost A M r) ∧
          ∀ i, |bracket A g μ n r f (r+1+i) - a i| ≤ e i ∧
            1/8 ≤ (amplitude A g μ (n+(r+1)+i) (seed A g μ (n+(r+1)) i)).re ∧
            ∃ x : Center A, x.val = run A g μ n (blocks r) f (offset A n f) (r+1+i) -
              a i • seed A g μ (n+(r+1)) i ∧ d i = 2*normH x ∧ e i = 2*normH (symPart A x) := by
  obtain ⟨U,hU⟩ := hm.source
  obtain ⟨C,hC,hsh⟩ := hm.shift
  obtain ⟨c,_,hp⟩ := hm.projection
  obtain ⟨b,hb,hr⟩ := rest_bound D hw hw'
  obtain ⟨B,_,ht⟩ := h.terminal
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), B*e ≤ 1/4 :=
    eventually_nhdsWithin_of_eventually_nhds (((continuous_const.mul continuous_id :
      Continuous fun x : ℝ => B*x).tendsto 0).eventually_le_const (by norm_num))
  filter_upwards [h.single,hU,hsh,hp,hr,ht,hsmall,eventually_rate hl b,eventually_even_rate hl b,
    price_small P,eventually_budget P D] with e h₀ hU hsh hp hr ht hB hrate hrate' hpr he
  intro A R M hM
  let T := testMass R M
  have hT : 0 ≤ T := by unfold T testMass; positivity
  have hu := (hU T hT).1
  have hj : 1 ≤ parityConstant (U T) T := by
    unfold parityConstant sourceConstant
    linarith [mul_nonneg hu.le hT,show 0 ≤ U T*T^2 by positivity]
  exact ⟨_,U T*T+C,budget A hj,fun r hR g μ hc hg n f hf =>
    parity_run h₀ (hU T hT).2 hsh hp hr hc hg he.1 hK hb.le hu.le hC.le he.2.1 hpr
      (he.2.2 A) (ht A g μ hc) hB hrate hrate' n hf hR hf.mass⟩

theorem Input.parity :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∀ r : ℕ, R+2 ≤ (r:ℝ) → ∃ F ≥ (0:ℝ), ∀ (g μ : ℝ), A.Critical g μ → 0 < g →
      ∀ n (f : Test), BoundedTest R M f →
        let a := Limit.scalar A g μ n r f
        ∀ i, ∃ x : Center A, x.val = run A g μ n (blocks r) f (offset A n f) (r+1+i) -
          a i • seed A g μ (n+(r+1)) i ∧
          normH (x - symPart A x) ≤ F * decay P ε ^ i ∧
          normH (symPart A x) + |a (i+1) - a i| ≤ F * (decay P ε * decay P ε)^i := by
  filter_upwards [h.source hm hK hl hw hw'] with ε hε
  intro A R M hM r hR
  obtain ⟨J,B,hb,ht⟩ := hε A R M hM
  let G := 2 * (B^(r+1) * initialCost A M r)
  let E := Budget.evenAmp J (s P ε) (decay P ε)
  let I := Budget.inc J (s P ε) (decay P ε)
  let F := Budget.fast J (s P ε) (decay P ε) * G
  let V := E*G + (J*E+I)*G
  refine ⟨max |F| |V|,(abs_nonneg _).trans (le_max_left ..),fun g μ hc hg n f hf => ?_⟩
  intro a i
  obtain ⟨d,e,hs,h₀,hi⟩ := ht r hR g μ hc hg n f hf
  obtain ⟨_,_,x,hx,hd,he⟩ := hi i
  obtain ⟨hv,ha⟩ := hb.parity hs h₀ i
  have h₁ := hb.remainder hs.toScalarStep zero_le_one le_rfl h₀ i
  refine ⟨x,hx,?_,?_⟩
  · refine (normH_sub ..).trans (le_trans ?_ (h₁.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self F).trans (le_max_left ..)) (pow_nonneg hb.rp.le i))))
    linarith [even_norm x]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_abs_self V).trans (le_max_right ..))
      (pow_nonneg (mul_nonneg hb.rp.le hb.rp.le) _))
    change _ + |Limit.scalar A g μ n r f (i+1)-Limit.scalar A g μ n r f i| ≤ _
    unfold V E I G
    linarith only [hv,ha,he,normH_nonneg (symPart A x)]

theorem Input.approximation :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∀ r : ℕ, R+2 ≤ (r:ℝ) → ∃ F ≥ (0:ℝ), ∀ (g μ : ℝ), A.Critical g μ → 0 < g →
      ∀ n (f : Test), BoundedTest R M f → ∀ i m, r+1+i ≤ m →
        |bracket A g μ n r f m - Limit.scalar A g μ n r f i| ≤ F * decay P ε ^ i := by
  filter_upwards [h.source hm hK hl hw hw'] with ε hε
  intro A R M hM r hR
  obtain ⟨J,B,hb,ht⟩ := hε A R M hM
  let G := 2 * (B^(r+1) * initialCost A M r)
  let F := Budget.fast J (s P ε) (decay P ε)*G
  let E := Budget.inc J (s P ε) (decay P ε)*G/(1-decay P ε)
  refine ⟨|F| + 2*|E|,by positivity,fun g μ hc hg n f hf i m hm => ?_⟩
  obtain ⟨d,e,hs,h₀,hi⟩ := ht r hR g μ hc hg n f hf
  obtain ⟨z,_,hz⟩ := hb.tail hs.toScalarStep zero_le_one le_rfl h₀
  have hv (j) : |Limit.scalar A g μ n r f j-z| ≤ |E| * decay P ε ^ j := by
    refine (hz j).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self E)
      (pow_nonneg hb.rp.le _)))
    unfold E G; exact le_of_eq (by ring)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_assoc (r+1)]
  have hj := pow_le_pow_of_le_one hb.rp.le hb.lt.le (Nat.le_add_right i k)
  have hf' := (hi (i+k)).1.trans ((hs.even_le _).trans
    (hb.remainder hs.toScalarStep zero_le_one le_rfl h₀ _))
  have hh := hf'.trans (mul_le_mul (le_abs_self F) hj (pow_nonneg hb.rp.le _) (abs_nonneg _))
  have hu := (hv (i+k)).trans (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
  refine (abs_sub_le _ (Limit.scalar A g μ n r f (i+k)) _).trans ?_
  have hlast : |z-Limit.scalar A g μ n r f i| ≤ |E| * decay P ε ^ i := by
    rw [abs_sub_comm]; exact hv i
  exact (add_le_add hh ((abs_sub_le _ z _).trans (add_le_add hu hlast))).trans_eq (by ring)

end
end ConformalPhi4.Limit
