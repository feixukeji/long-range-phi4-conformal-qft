import ConformalQFT.WeakFamily
import ConformalPhi4.BMS.AnalyticProduct
import ConformalPhi4.WardWeightedActivity

/-! Uniform bounds for the factors in a fluctuation integral at varying
backgrounds. Positivity of the limiting quartic coordinate suffices. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option Elab.async false

variable {ι : Type} {l : Filter ι} {X : Finset Blk} {L : ℕ}
    {κ α : ℝ} {g m : ι → ℂ} {g' m' : ℂ} {c : ι → ℝ} {c' : ℝ}

def scalarMin (g m : ℂ) (c : ℝ) :=
  3*g.re*c^2 - m.re*c - (m.re - 6*g.re*c)^2/(4*g.re)

lemma minimum_weight {g : ℂ} (hg : 0 < g.re) (m : ℂ) (c : ℝ)
    {H : ℕ} (ho : Odd H) (φ : Patch X) :
    ‖Complex.exp (-meshPotential H ∅ g m c φ)‖ ≤ Real.exp (-(X.card*scalarMin g m c)) := by
  have h (t : ℝ) : scalarMin g m c ≤ (onsite g m c t).re := by
    simp only [scalarMin,onsite,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,wick4,wick2]
    rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < 4*g.re)]
    linarith only [sq_nonneg (2*g.re*t^2 + (m.re - 6*g.re*c))]
  have hh : (H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp,neg_le_neg_iff,meshPotential,Complex.re_sum]
  have he : (X.card:ℝ)*scalarMin g m c = ∑ _ : X, scalarMin g m c := by simp
  rw [he]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.re_sum]
  have hc := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := sampleSet H ∅ a.val)
    fun z _ => h (sampleValue H φ a z)) (by positivity : 0 ≤ (H:ℝ)^3)
  simpa only [sampleSet,Finset.sdiff_empty,Finset.sum_const,volume ho,nsmul_eq_mul,
    Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero 3 hh)] using hc

theorem bounded_weight (X : Finset Blk) (hg : Tendsto g l (𝓝 g')) (hp : 0 < g'.re)
    (hm : Tendsto m l (𝓝 m')) (hc : Tendsto c l (𝓝 c')) :
    ∃ M ≥ (0:ℝ), ∀ᶠ i in l, ∀ {H : ℕ}, Odd H → ∀ φ : Patch X,
      ‖Complex.exp (-meshPotential H ∅ (g i) (m i) (c i) φ)‖ ≤ M := by
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hg
  have hr' := Complex.continuous_re.continuousAt.tendsto.comp hm
  have ht : Tendsto (fun i => scalarMin (g i) (m i) (c i)) l (𝓝 (scalarMin g' m' c')) :=
    (((hr.const_mul 3).mul (hc.pow 2)).sub (hr'.mul hc)).sub
      (((hr'.sub ((hr.const_mul 6).mul hc)).pow 2).div (hr.const_mul 4) (by positivity))
  let b := Real.exp (-(X.card*scalarMin g' m' c'))
  refine ⟨b+1,by unfold b; positivity,?_⟩
  filter_upwards [hr.eventually_const_lt hp,
    (ht.const_mul (X.card:ℝ)).neg.rexp.eventually_le_const (lt_add_one b)] with i hi hb H hH φ
  exact (minimum_weight hi _ _ hH φ).trans hb

lemma fluct_one (hk : 0 ≤ κ) (ha : 0 ≤ α) (ζ : Patch X) :
    1 ≤ fluctReg κ α ζ := by
  rw [fluctReg,largeReg,← Real.exp_add]
  exact Real.one_le_exp (add_nonneg (mul_nonneg hk (CubeSobolev.gradient_nn ζ))
    (mul_nonneg ha (CubeSobolev.mass_nn ζ)))

lemma shifted_r {R : ι → Patch X → ℂ} {φ : ι → Patch X} {ψ : Patch X} {h B : ℝ}
    (hk : 0 ≤ κ) (ha : 0 ≤ α) (hB : 0 ≤ B)
    (hR : ∀ᶠ i in l, WeakJet.Bounded h κ B (R i)) (hφ : Tendsto φ l (𝓝 ψ)) :
    ∃ M ≥ (0:ℝ), ∀ᶠ i in l, Continuous (R i) ∧
      ∀ ζ, ‖R i (ζ+φ i)‖ ≤ M * fluctReg (3*κ) α ζ := by
  obtain ⟨C,hC,hc⟩ := largeReg_locally_bounded (by positivity : 0 ≤ 2*κ) ψ
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [hR,hφ.eventually hc] with i hi hci
  refine ⟨hi.1.smooth.continuous,fun ζ => ?_⟩
  have h₁ : largeReg (2*κ) ζ ≤ fluctReg (3*κ) α ζ := by
    rw [fluctReg,largeReg,largeReg,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_nonneg hk (CubeSobolev.gradient_nn ζ),mul_nonneg ha (CubeSobolev.mass_nn ζ)]
  refine (BMS.Order.Line.field_value hB hi.2 _).trans ?_
  rw [mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left ((largeReg_add_le hk ζ _).trans (mul_le_mul h₁ hci
    (Real.exp_pos _).le (zero_le_one.trans (fluct_one (by positivity) ha ζ)))) hB

lemma direction_six (hak : α ≤ κ) (ha : 0 < α) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M ≥ (0:ℝ), ∀ ζ : Patch X, (max R (directionNorm 6 (by decide) X ζ))^6 ≤
      M * fluctReg κ α ζ := by
  obtain ⟨K,hK,H⟩ := pointwise_fluctuation_bound 6 6 (by decide)
  let b := K * α ^ (-(↑(6:ℕ):ℝ) / 2)
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨max (R^6) b,le_trans hb (le_max_right ..),fun ζ => ?_⟩
  have hp := fluct_one (ha.le.trans hak) ha.le ζ
  rcases le_total (directionNorm 6 (by decide) X ζ) R with h|h
  · rw [max_eq_left h]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ R^6) hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hp))
  · rw [max_eq_right h]
    exact (H ha hak ζ 6 le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hp))

theorem shifted_q (hx : IsPoly L 0 X) (hl : 0 < L) (hak : α ≤ 3*κ) (ha : 0 < α)
    {A : ℝ} (hA : 1 ≤ A) {N : ι → ℕ} (ho : ∀ i, Odd (N i))
    {C : ι → Site → ℝ} {w : ι → Kernels} (hw : ∀ i, KernelBound (N i) A (w i))
    (hc : ∀ i, CovBound (N i) A (C i))
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ)) (hg : Tendsto g l (𝓝 g')) :
    ∃ M ≥ (0:ℝ), ∀ᶠ i in l, Continuous (meshQ (hσ := by decide) (σ := 6) (X := X)
      (N i) L 0 (g i) (C i) (w i)) ∧
      ∀ ζ, ‖meshQ (N i) L 0 (g i) (C i) (w i) (ζ+φ i)‖ ≤ M * fluctReg (3*κ) α ζ := by
  by_cases hX : X.card ≤ 2
  swap
  · simp only [meshQ_large (lt_of_not_ge hX),norm_zero]
    exact ⟨0,le_rfl,Eventually.of_forall fun _ => ⟨continuous_const,by simp⟩⟩
  obtain ⟨R,hR,hb⟩ := direction_bounded hφ
  obtain ⟨M,hM,H⟩ := direction_six (X := X) hak ha hR
  have hp := Q.price_pos 0 hA
  refine ⟨Q.price 0 A * (‖g'‖+1)^2 * (2^6*M),by positivity,?_⟩
  filter_upwards [hb,hg.norm.eventually_le_const (lt_add_one _)] with i hi hi'
  have T : TraceBound 6 (by decide) X := trace_bound_uniform (by decide)
  obtain ⟨U,hU⟩ := Q.activity 0 (ho i) hl 0 T hA (hw i) (hc i) (g i)
  refine ⟨hU ▸ U.smooth.continuous,?_⟩
  intro ζ
  let q := directionNorm 6 (by decide) X
  let D := 2*max R (q ζ)
  have hd : 1 ≤ D := by unfold D; linarith [le_max_left R (q ζ)]
  have hq : q (ζ+φ i) ≤ D := (map_add_le_add q ζ (φ i)).trans (by
    unfold D
    linarith [le_max_left R (q ζ),le_max_right R (q ζ),show q (φ i) ≤ R from hi])
  have h := (Q.local_jets 0 (ho i) hl hx hX T hA (hw i) (hc i) (ζ+φ i) (g i) hd
    le_rfl hq).bound 0 le_rfl Fin.elim0 (fun j => Fin.elim0 j)
  rw [iteratedFDeriv_zero_apply] at h
  refine h.trans ?_
  rw [mul_assoc (Q.price 0 A * (‖g'‖+1)^2),mul_assoc ((2:ℝ)^6)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi' 2) hp.le)
    (by unfold D; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (H ζ) (by positivity))
    (by positivity) (by positivity)

end
end ConformalQFT.Lattice.Mesh
