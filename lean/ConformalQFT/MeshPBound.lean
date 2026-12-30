import ConformalQFT.MeshStability
import ConformalPhi4.BMS.PBound

/-! B4 for a single mesh block. The difference of the two actions is
estimated before exponentiation, so their common quartic term cancels
at highest order. Both endpoint bounds use the smaller fourth moment. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ENNReal ContDiff

open private PotentialEstimate.W PotentialEstimate.W_smooth PotentialEstimate.coeff
  from ConformalPhi4.BMS.Potential
open private PEstimate.scalar_gap PEstimate.poly PEstimate.jet_exp_diff PEstimate.price
  PEstimate.price_two PEstimate.decay PEstimate.polynomial_regulator
  PEstimate.joint_dominates PEstimate.divide from ConformalPhi4.BMS.PBound
open private Samples sample_deriv sample_maps sample_mass sample_action sample_quartic
  from ConformalQFT.MeshStability

noncomputable section

variable {B d h s b b' Z : ℝ} {g m : ℂ}

section Finite

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι] {w : ℝ}

private def scalarDiff (g m : ℂ) (b b' u t : ℝ) :=
  PotentialEstimate.W g m b (u+t) - PotentialEstimate.W g m b' t

private lemma scalarDiff_smooth (g m : ℂ) (b b' u : ℝ) (j : ℕ) :
    ContDiff ℝ j (scalarDiff g m b b' u) :=
  ((PotentialEstimate.W_smooth g m b j).comp (contDiff_const.add contDiff_id)).sub
    (PotentialEstimate.W_smooth g m b' j)

private lemma scalarDiff_bound (hB : 1 ≤ B) (hd : 0 ≤ d) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (hb : |b| ≤ B) (hb' : |b'| ≤ B) (hh : 0 ≤ h) (hZ : 1 ≤ Z)
    (hs : 0 < s) (hs' : s ≤ 1) (hsh : s*h ≤ Z)
    {u v t : ℝ} (hu : |u| ≤ Z) (ht : t = u+v ∨ t = v) (j : ℕ) :
    h^j * ‖iteratedDeriv j (scalarDiff g m b b' u) v‖ ≤
      PEstimate.poly B * (d/s^3) * Z^5 * (1 + s^4 * t^4) := by
  have hc : ContDiff ℝ j (fun y => PotentialEstimate.W g m b (u+y)) :=
    (PotentialEstimate.W_smooth g m b j).comp (contDiff_const.add contDiff_id)
  have huv : |u+v-v| ≤ Z := by rwa [add_sub_cancel_right]
  have ht' : max |u+v| |v| ≤ |t|+Z := by
    have h₁ := (abs_sub_abs_le_abs_sub _ _).trans huv
    rw [abs_sub_comm] at huv
    have h₂ := (abs_sub_abs_le_abs_sub _ _).trans huv
    rcases ht with rfl | rfl <;> exact max_le (by linarith) (by linarith)
  unfold scalarDiff
  rw [iteratedDeriv_fun_sub hc.contDiffAt (PotentialEstimate.W_smooth g m b' j).contDiffAt,
    iteratedDeriv_comp_const_add]
  exact PEstimate.scalar_gap hB hd hg hm hb hb' hh hZ hs hs' hsh huv ht' j

/-- Sum the estimates for the translated scalar differences. A common
weight and total mass at most one give a bound independent of the grid. -/
private lemma finite_gap (p : Seminorm ℝ V) (T : ι → V →L[ℝ] ℝ)
    (hT : ∀ i ψ, |T i ψ| ≤ p ψ) (hw : 0 ≤ w) (hmass : (∑ _ : ι, w) ≤ 1)
    (hB : 1 ≤ B) (hd : 0 ≤ d) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (hb : |b| ≤ B) (hb' : |b'| ≤ B) (hh : 0 ≤ h) (hZ : 1 ≤ Z)
    (hs : 0 < s) (hs' : s ≤ 1) (hsh : s*h ≤ Z)
    (ζ φ ξ : V) (hz : p ζ ≤ Z) (hx : ξ = ζ+φ ∨ ξ = φ)
    {f f' : V → ℂ} {Q : ℝ}
    (hf : f = fun ψ => ∑ i, (w • (PotentialEstimate.W g m b ∘ T i)) ψ)
    (hf' : f' = fun ψ => ∑ i, (w • (PotentialEstimate.W g m b' ∘ T i)) ψ)
    (hQ : Q = ∑ i, w * (T i ξ)^4) (j : ℕ) :
    PotentialEstimate.coeff p h (fun ψ => f (ζ+ψ) - f' ψ) φ j ≤
      ENNReal.ofReal (PEstimate.poly B * (d/s^3) * Z^5 * (1 + s^4 * Q)) := by
  let F (i : ι) := w • (scalarDiff g m b b' (T i ζ) ∘ T i)
  have hc (i : ι) : ContDiff ℝ j (F i) :=
    contDiff_const.smul ((scalarDiff_smooth g m b b' (T i ζ) j).comp (T i).contDiff)
  have he : (fun ψ => f (ζ+ψ) - f' ψ) = fun ψ => ∑ i, F i ψ := by
    funext ψ
    rw [hf, hf', ← Finset.sum_sub_distrib]
    simp only [F, Pi.smul_apply, Function.comp_apply, scalarDiff, map_add, smul_sub]
  let A := PEstimate.poly B * (d/s^3) * Z^5
  have hA : 0 ≤ A := by
    have := zero_le_one.trans hZ
    unfold A PEstimate.poly
    positivity
  have hsum : (∑ i, w * (A * (1 + s^4 * (T i ξ)^4))) ≤ A * (1 + s^4 * Q) := by
    calc
      _ = ∑ i, A * (w + s^4 * (w * (T i ξ)^4)) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hQ]
        exact mul_le_mul_of_nonneg_left (add_le_add hmass le_rfl) hA
  rw [he]
  unfold PotentialEstimate.coeff jetCoeff sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hh _)]
  apply ENNReal.ofReal_le_ofReal
  rw [iteratedFDeriv_fun_sum_apply (f := F) (fun i _ => (hc i).contDiffAt), _root_.sum_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hh j)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans hsum
  have hder := sample_deriv (scalarDiff_smooth g m b b' (T i ζ) j) hw (T i) φ
    (fun r => (v r).val) (fun r => (hT i _).trans (v r).property)
  refine (mul_le_mul_of_nonneg_left hder (pow_nonneg hh j)).trans ?_
  rw [mul_left_comm (h^j) w]
  have ht : T i ξ = T i ζ + T i φ ∨ T i ξ = T i φ := by
    rcases hx with rfl | rfl
    · exact Or.inl (map_add _ _ _)
    · exact Or.inr rfl
  exact mul_le_mul_of_nonneg_left
    (scalarDiff_bound hB hd hg hm hb hb' hh hZ hs hs' hsh ((hT i ζ).trans hz) ht j) hw

end Finite

section Block

variable {n σ M : ℕ} {hσ : 2 ≤ σ} {l : Blk}
local notation "V" => BMS.Field σ hσ (Singleton.singleton l)
local notation "p₀" => directionNorm σ hσ (Singleton.singleton l)

private lemma active_one (M : ℕ) (l : Blk) : active M ∅ {l} ≤ 1 :=
  (Finset.card_filter_le ..).trans_eq (Finset.card_singleton l)

private lemma block_gap (hM : Odd M) (hσ' : 4 ≤ σ) (hB : 1 ≤ B)
    (hd : 0 ≤ d) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hh : 0 ≤ h) (hZ : 1 ≤ Z) (hs : 0 < s) (hs' : s ≤ 1) (hsh : s*h ≤ Z)
    (ζ φ ξ : V) (hz : p₀ ζ ≤ Z) (hx : ξ = ζ+φ ∨ ξ = φ) (j : ℕ) :
    PotentialEstimate.coeff p₀ h (fun ψ =>
      -meshPotential M ∅ g m b (ζ+ψ) - -meshPotential M ∅ g m b' ψ) φ j ≤
      ENNReal.ofReal (PEstimate.poly B * (d/s^3) * Z^5 * (1 + s^4 * quartic M ∅ ξ)) := by
  obtain ⟨T,hT,he⟩ := sample_maps hM hσ' (X := {l}) (hσ := hσ) ∅
  have hmass : (∑ _ : Samples M ∅ {l}, ((M:ℝ)^3)⁻¹) ≤ 1 :=
    (sample_mass hM ∅ {l}).trans (by exact_mod_cast active_one M l)
  exact finite_gap p₀ T hT (by positivity) hmass hB hd hg hm hb hb' hh hZ hs hs' hsh
    ζ φ ξ hz hx (sample_action he g m b) (sample_action he g m b') (sample_quartic he ξ) j

private lemma fourth_nonneg (M : ℕ) (φ : V) : 0 ≤ quartic M ∅ φ := by
  unfold quartic
  positivity

private lemma fourth_zero (hM : Odd M) (hσ' : 4 ≤ σ) : quartic M ∅ (0 : V) = 0 := by
  obtain ⟨T,_,he⟩ := sample_maps hM hσ' (X := {l}) (hσ := hσ) ∅
  rw [sample_quartic he]
  simp

private lemma common_endpoint (hM : Odd M) (hσ' : 4 ≤ σ) (hd : 0 < d)
    (ζ φ : V) (he : s^4 = d ∨ φ = 0) :
    ∃ ξ : V, (ξ = ζ+φ ∨ ξ = φ) ∧
      s^4 * quartic M ∅ ξ ≤ d * quartic M ∅ (ζ+φ) ∧
      s^4 * quartic M ∅ ξ ≤ d * quartic M ∅ φ := by
  rcases he with he | he
  · rw [he]
    rcases le_total (d * quartic M ∅ (ζ+φ)) (d * quartic M ∅ φ) with h | h
    · exact ⟨_, Or.inl rfl, le_rfl, h⟩
    · exact ⟨_, Or.inr rfl, h, le_rfl⟩
  · refine ⟨φ, Or.inr rfl, ?_, ?_⟩ <;> rw [he, fourth_zero hM hσ', mul_zero]
    · exact mul_nonneg hd.le (fourth_nonneg _ _)
    · rw [mul_zero]

private lemma difference_pointwise (hM : Odd M) (hσ' : 4 ≤ σ) (hB : 1 ≤ B)
    (hd : 0 < d) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hh : 0 < h)
    (hst : ∀ c : ℝ, |c| ≤ B → ∀ ψ : V,
      BMS.Order.fieldJet n h (fun t => Complex.exp (-meshPotential M ∅ g m c t)) ψ ≤
        ENNReal.ofReal (2 ^ active M ∅ {l} * Real.exp (-(d/4) * quartic M ∅ ψ)))
    (hZ : 1 ≤ Z) (hs : 0 < s) (hs' : s ≤ 1) (hsh : s*h ≤ Z)
    (ζ φ : V) (hz : p₀ ζ ≤ Z) (he : s^4 = d ∨ φ = 0) :
    BMS.Order.fieldJet n h (localDifference M g m b b' ζ) φ ≤
      ENNReal.ofReal (8 * PEstimate.price n * PEstimate.poly B * (d/s^3) * Z^5) := by
  obtain ⟨ξ,hx,h₁,h₂⟩ := common_endpoint hM hσ' hd ζ φ he
  let q := s^4 * quartic M ∅ ξ
  have hq : 0 ≤ q := mul_nonneg (by positivity) (fourth_nonneg _ _)
  let F (c : ℝ) (ψ : V) := -meshPotential M ∅ g m c ψ
  have hF (c : ℝ) : ContDiff ℝ n (F c) :=
    (contDiff_infty.mp (potential_smooth hM hσ' ∅ g m c) n).neg
  have bound (c : ℝ) (hc : |c| ≤ B) (ψ : V) (hle : q ≤ d * quartic M ∅ ψ) :
      BMS.Order.fieldJet n h (fun t => Complex.exp (F c t)) ψ ≤
        ENNReal.ofReal (2 * Real.exp (-(q/4))) := by
    refine (hst c hc ψ).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul ((pow_le_pow_right₀ one_le_two (active_one M l)).trans_eq (pow_one _))
      (Real.exp_le_exp.mpr (by linarith only [hle])) (Real.exp_pos _).le zero_le_two
  have hleft : BMS.Order.fieldJet n h (fun ψ => Complex.exp (F b (ζ+ψ))) φ ≤
      ENNReal.ofReal (2 * Real.exp (-(q/4))) := by
    let E := fun ψ : V => Complex.exp (F b ψ)
    change BMS.Order.fieldJet n h (fun ψ => E (ζ+ψ)) φ ≤ _
    unfold BMS.Order.fieldJet
    simp only [iteratedFDeriv_comp_add_left]
    exact bound b hb _ h₁
  have hright := bound b' hb' _ h₂
  have hp := zero_lt_two.trans_le (PEstimate.price_two n)
  have hpoly : 0 ≤ PEstimate.poly B := by unfold PEstimate.poly; positivity
  have hZ' := zero_lt_one.trans_le hZ
  have ha : 0 ≤ PEstimate.poly B * (d/s^3) * Z^5 * (1+q) := by positivity
  have hf : ContDiff ℝ n (fun ψ => F b (ζ+ψ)) := (hF b).comp (contDiff_const.add contDiff_id)
  refine (PEstimate.jet_exp_diff hh.le ha (by positivity) hf (hF b') hleft hright
    (fun j _ => block_gap hM hσ' hB hd.le hg hm hb hb' hh.le hZ hs hs' hsh ζ φ ξ hz hx j)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  linarith only [mul_le_mul_of_nonneg_left (PEstimate.decay q)
    (show 0 ≤ PEstimate.price n * PEstimate.poly B * (d/s^3) * Z^5 by positivity)]

end Block

/-- Mesh B4 with constants independent of the odd grid size and block. -/
theorem difference_uniform (n σ : ℕ) (hs : 4 ≤ σ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (κ α₀ H : ℝ), 0 < κ → 0 < α₀ → 1 ≤ H →
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (M : ℕ), Odd M → ∀ (l : Blk) (g m : ℂ) (b b' d h hstar α : ℝ), 0 < d → d ≤ d₀ →
    d / 2 ≤ g.re → ‖g‖ ≤ 3 * d → ‖m‖ ≤ d → |b| ≤ B → |b'| ≤ B →
    0 < h → d * h^4 ≤ c₀^4 → 0 < hstar → hstar ≤ H → α₀ ≤ α →
    let f := localDifference (σ := σ) (hσ := (by decide : 2 ≤ 4).trans hs) (x := l) M g m b b'
    BMS.Order.jointNorm n h κ α f ≤ ENNReal.ofReal (C * d ^ (1/4 : ℝ)) ∧
    BMS.Order.fluctNorm n hstar κ α f ≤ ENNReal.ofReal (C * d) := by
  obtain ⟨c₁,hc₁,d₁,hd₁,hstable⟩ := stable_radius n B hB
  let c := min c₁ 1
  have hc : 0 < c := lt_min hc₁ one_pos
  have hc' : c ≤ 1 := min_le_right _ _
  have hcc : c^4 ≤ c₁^4 := pow_le_pow_left₀ hc.le (min_le_left _ _) 4
  refine ⟨c,hc,?_⟩
  intro κ α₀ H hκ hα hH
  obtain ⟨D,hD,hreg⟩ := PEstimate.polynomial_regulator σ hs hκ hα hH
  have hH' := zero_lt_one.trans_le hH
  have hp := zero_lt_two.trans_le (PEstimate.price_two n)
  have hB' := zero_lt_one.trans_le hB
  have ht : 0 < 8 * PEstimate.price n * PEstimate.poly B := by unfold PEstimate.poly; positivity
  refine ⟨_, mul_pos ht hD, min d₁ (c^4/H^4), by positivity, ?_⟩
  intro M hM l g m b b' d h hstar α hd hd₀ hr hg hm hb hb' hh hh₀ hstar₀ hstarH ha
  let hσ := (by decide : 2 ≤ 4).trans hs
  let p := directionNorm σ hσ {l}
  have hZ (ζ : BMS.Field σ hσ {l}) : 1 ≤ H + p ζ :=
    hH.trans (le_add_of_nonneg_right (apply_nonneg _ _))
  have hz (ζ : BMS.Field σ hσ {l}) : p ζ ≤ H + p ζ := le_add_of_nonneg_left hH'.le
  obtain ⟨hd₁',hd₂⟩ := le_min_iff.mp hd₀
  have hst (r : ℝ) (hr₀ : 0 < r) (hr' : d*r^4 ≤ c^4) (t : ℝ) (hbt : |t| ≤ B) :=
    hstable (X := {l}) (hσ := hσ) hs hM ∅ g m t d r hd hd₁' hr hg hm hbt hr₀ (hr'.trans hcc)
  constructor
  · refine iSup_le fun ζ => iSup_le fun φ => ?_
    let s := d^(1/4 : ℝ)
    have hs₀ : 0 < s := by unfold s; positivity
    have hs₄ : s^4 = d := by
      unfold s
      rw [← Real.rpow_mul_natCast hd.le]
      norm_num
    have hs₁ : s ≤ 1 := by
      apply (pow_le_pow_iff_left₀ hs₀.le zero_le_one (by decide : 4 ≠ 0)).mp
      rw [hs₄, one_pow]
      exact hd₂.trans ((div_le_self (pow_nonneg hc.le 4) (one_le_pow₀ hH)).trans
        (pow_le_one₀ hc.le hc'))
    have hsh : s*h ≤ H + p ζ := by
      refine le_trans ?_ (hc'.trans (hZ ζ))
      apply (pow_le_pow_iff_left₀ (mul_pos hs₀ hh).le hc.le (by decide : 4 ≠ 0)).mp
      rw [mul_pow, hs₄]
      exact hh₀
    have hi := difference_pointwise hM hs hB hd hg hm hb hb' hh (hst h hh hh₀)
      (hZ ζ) hs₀ hs₁ hsh ζ φ (hz ζ) (Or.inl hs₄)
    rw [show d/s^3 = s by rw [div_eq_iff (by positivity), ← hs₄]; ring] at hi
    have hj : 0 < jointReg κ α ζ φ := by unfold jointReg fluctReg largeReg; positivity
    exact PEstimate.divide ht.le hs₀.le hD.le hj ((hreg ha ζ).trans
      (mul_le_mul_of_nonneg_left (PEstimate.joint_dominates hκ α ζ φ) hD.le)) hi
  · refine iSup_le fun ζ => ?_
    have hstar' : d * hstar^4 ≤ c^4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hstar₀.le hstarH 4) hd.le).trans
        ((le_div_iff₀ (by positivity)).mp hd₂)
    have hsh : 1*hstar ≤ H + p ζ := by
      rw [one_mul]
      exact hstarH.trans (le_add_of_nonneg_right (apply_nonneg _ _))
    have hi := difference_pointwise hM hs hB hd hg hm hb hb' hstar₀ (hst hstar hstar₀ hstar')
      (hZ ζ) zero_lt_one le_rfl hsh ζ 0 (hz ζ) (Or.inr rfl)
    rw [one_pow, div_one] at hi
    exact PEstimate.divide ht.le hd.le hD.le (by unfold fluctReg largeReg; positivity) (hreg ha ζ) hi

end
end ConformalQFT.Lattice.Mesh
