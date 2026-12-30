import ConformalQFT.MeshPairJets
import ConformalQFT.MeshStability

/-! Global polymer bounds for the weighted two-site activity. The estimate
on the mesh fourth moment and the continuous regulator are kept separate. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff ENNReal
open private quartic_nonneg from ConformalQFT.MeshPointwise
noncomputable section
set_option maxHeartbeats 1600000

namespace Q
variable {σ H L i n : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {A h d κ : ℝ}
    {C : Site → ℝ} {w : Kernels} {g m : ℂ}
local notation "V" => BMS.Field σ hσ X
local notation "q" => directionNorm σ hσ X

def weighted (H L i : ℕ) (g m : ℂ) (C : Site → ℝ) (w : Kernels) (φ : V) :=
  meshQ H L i g C w φ * Complex.exp (-meshPotential H ∅ g m (C 0) φ)

lemma weighted_zero (hn : 2 < X.card) (H L i : ℕ) (g m : ℂ) (C : Site → ℝ) (w : Kernels) :
    weighted (hσ := hσ) (X := X) H L i g m C w = fun _ => 0 := by
  funext φ
  rw [weighted,meshQ_large hn,zero_mul]

def fee (n : ℕ) (A : ℝ) := (n+1:ℝ) * price n A * 9 * 4

lemma fee_pos (n : ℕ) (ha : 1 ≤ A) : 0 < fee n A := by
  have := price_pos n ha
  unfold fee
  positivity

lemma product_bound (hs : 4 ≤ σ) (hH : Odd H) (hl : 0 < L) (hp : IsPoly L i X)
    (hn : X.card ≤ 2) (ha : 1 ≤ A) (hw : KernelBound H A w) (hc : CovBound H A C)
    (hg : ‖g‖ ≤ 3 * d) (hh : 0 < h) (φ : V)
    (hv : BMS.Order.fieldJet n h (fun ψ => Complex.exp (-meshPotential H ∅ g m (C 0) ψ)) φ ≤
      ENNReal.ofReal (2 ^ active H ∅ X * Real.exp (-(d/4) * quartic H ∅ φ)))
    {R : ℝ} (hr : 1 ≤ R) (hh' : h ≤ R) (hφ : q φ ≤ R) :
    BMS.Order.fieldJet n h (weighted H L i g m C w) φ ≤
      ENNReal.ofReal (fee n A * d^2 * R^6 * Real.exp (-(d/4) * quartic H ∅ φ)) := by
  have hQ := local_jets n hH hl hp hn (trace_bound_uniform hs) ha hw hc φ g hr hh' hφ
  have he : ContDiff ℝ n (fun ψ : V => Complex.exp (-meshPotential H ∅ g m (C 0) ψ)) :=
    ((potential_smooth hH hs ∅ g m (C 0)).neg.cexp).of_le (mod_cast le_top)
  refine (QEstimate.jet_mul hh.le hQ.smooth he φ).trans
    ((mul_le_mul (QEstimate.jet_le hh.le hQ) hv zero_le zero_le).trans ?_)
  have hP := price_pos n ha
  have hr₀ := zero_le_one.trans hr
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : active H ∅ X ≤ 2 := (Finset.card_filter_le _ _).trans hn
  have htwo : (2:ℝ)^active H ∅ X ≤ 4 :=
    (pow_le_pow_right₀ one_le_two hcard).trans_eq (by norm_num)
  calc
    _ ≤ (n+1:ℝ) * (price n A * (3*d)^2 * R^6) *
        (4 * Real.exp (-(d/4) * quartic H ∅ φ)) := by gcongr
    _ = _ := by unfold fee; ring

lemma absorption (hs : 4 ≤ σ) (hk : 0 < κ) :
    ∃ K > (0:ℝ), ∀ {H L i : ℕ}, Odd H → 0 < L → ∀ {X : Finset Blk}, IsPoly L i X →
      X.card ≤ 2 → ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ (φ : BMS.Field σ hσ X),
      (max (d ^ (-(1/4:ℝ))) (directionNorm σ hσ X φ)) ^ 6 ≤
        K * d ^ (-(6:ℝ)/4) * Real.exp (1/4 * d * quartic H ∅ φ) * largeReg κ φ := by
  obtain ⟨K,hK,ha⟩ := Mesh.pointwise_field_bound 6 σ hs κ (1/4) hk (by norm_num)
  refine ⟨K+1,by positivity,?_⟩
  intro M L i hM hl Y hp hn d hd hd' φ
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM.pos
  have hv : (1/2:ℝ) ≤ remaining M ∅ Y := by
    rw [remaining_eq hM hp.2,Finset.sdiff_empty,region_card hM hp.2,
      Nat.cast_mul,Nat.cast_pow,mul_div_cancel_right₀ _ (by positivity)]
    exact le_trans (by norm_num : (1/2:ℝ) ≤ 1) (by exact_mod_cast Finset.card_pos.mpr hp.1.1)
  have hu := ha hl hp (hn.trans (by decide)) hM ∅ hv d ⟨hd,hd'⟩ φ 6 le_rfl
  push_cast at hu
  have hg := CubeSobolev.gradient_nn φ
  have hu' := quartic_nonneg M ∅ φ
  have h₁ : 1 ≤ Real.exp (1/4*d*quartic M ∅ φ) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 1 ≤ largeReg κ φ := Real.one_le_exp_iff.mpr (by positivity)
  rcases le_total (directionNorm σ hσ Y φ) (d ^ (-(1/4:ℝ))) with h | h
  · rw [max_eq_left h,← Real.rpow_mul_natCast hd.le,
      show -(1/4:ℝ) * (↑(6:ℕ)) = -6/4 by norm_num]
    exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ K+1)).trans
      ((le_mul_of_one_le_right (by positivity) h₁).trans (le_mul_of_one_le_right (by positivity) h₂))
  · rw [max_eq_right h]
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.exp_pos _).le)
      (zero_le_one.trans h₂))

end Q

theorem meshQ_uniform (n σ : ℕ) (hs : 4 ≤ σ) (A κ : ℝ) (ha : 1 ≤ A) (hk : 0 < κ) :
    ∃ c₀ > (0:ℝ), ∀ L : ℕ, 1 ≤ L → ∀ B p : ℝ, 1 ≤ B →
    ∃ K > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ H : ℕ, Odd H →
    ∀ (i : ℕ) (g m : ℂ) (w : Kernels) (C : Site → ℝ) (d h hstar : ℝ),
      0 < d → d ≤ d₀ → d / 2 ≤ g.re → ‖g‖ ≤ 3 * d → ‖m‖ ≤ d →
      KernelBound H A w → CovBound H A C →
      0 < h → d * h^4 ≤ c₀^4 → 0 < hstar → hstar ≤ B →
      let F := fun X (φ : BMS.Field σ ((by decide : 2 ≤ 4).trans hs) X) =>
        meshQ H L i g C w φ * Complex.exp (-meshPotential H ∅ g m (C 0) φ)
      BMS.Order.globalFieldNorm (hσ := (by decide : 2 ≤ 4).trans hs) n L i p h κ F ≤
        ENNReal.ofReal (K * d ^ (1/2 : ℝ)) ∧
      BMS.Order.globalZeroNorm (hσ := (by decide : 2 ≤ 4).trans hs) n L i p hstar F ≤
        ENNReal.ofReal (K * d ^ 2) := by
  let hσ := (by decide : 2 ≤ 4).trans hs
  obtain ⟨c,hc,d₁,hd₁,stable⟩ := stable_radius n A ha
  obtain ⟨U,hU,absorb⟩ := Q.absorption (hσ := hσ) hs hk
  refine ⟨min c 1,by positivity,?_⟩
  intro L hL B p hB
  have hl : 0 < L := hL
  have hb := zero_lt_one.trans_le hB
  have hf := Q.fee_pos n ha
  let M := Q.fee n A * (U + B^6)
  have hM : 0 < M := by unfold M; positivity
  have ht : 0 < QEstimate.total L p M := mul_pos
    (mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) (QEstimate.cap_pos hl p)) hM
  refine ⟨QEstimate.total L p M,ht,min (min d₁ 1) (c^4 / B^4),by positivity,?_⟩
  intro H hH i g m w C d h hstar hd hd₀ hr hg hm hw hC hh hh' hs₁ hs₂
  let F := fun X => Q.weighted (hσ := hσ) (X := X) H L i g m C w
  have hd' := hd₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd'' := hd₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh₁ := hh'.trans (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 4)
  have hh₂ := hh'.trans (pow_le_one₀ (by positivity) (min_le_right _ _))
  have hstar' : d * hstar^4 ≤ c^4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.le hs₂ 4) hd.le).trans
      ((le_div_iff₀ (by positivity : 0 < B^4)).mp (hd₀.trans (min_le_right _ _)))
  have hstable {X : Finset Blk} (r : ℝ) (hr' : 0 < r) (hr'' : d * r^4 ≤ c^4) :=
    stable (X := X) (hσ := hσ) hs hH ∅ g m (C 0) d r hd hd'' hr hg hm (hC 0).1 hr' hr''
  constructor
  · refine QEstimate.global_le hl i p (fun X => BMS.Order.fieldNorm n h κ (F X)) hM
      (by positivity) ?_ ?_
    · intro X hp hn
      refine iSup_le fun φ => ?_
      have hR : 0 < largeReg κ φ := Real.exp_pos _
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hR).ne'
        ENNReal.ofReal_ne_top,← ENNReal.ofReal_mul' hR.le]
      have h₁ : 1 ≤ d ^ (-(1/4:ℝ)) := QEstimate.radius_le hd (by simpa using hd')
      have hj := Q.product_bound hs hH hl hp hn ha hw hC hg hh φ (hstable h hh hh₁ φ)
        (h₁.trans (le_max_left _ (directionNorm σ hσ X φ)))
        ((QEstimate.radius_le hd hh₂).trans (le_max_left _ _)) (le_max_right _ _)
      refine hj.trans (ENNReal.ofReal_le_ofReal
        ((QEstimate.combine hf hd (absorb hH hl hp hn hd hd' φ)).trans ?_))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) hf.le) (by positivity)) hR.le
    · intro X hn
      simp [F,Q.weighted_zero hn,BMS.Order.fieldNorm,QEstimate.jet_zero]
  · refine QEstimate.global_le hl i p (fun X => BMS.Order.zeroFieldNorm n hstar (F X)) hM
      (by positivity) ?_ ?_
    · intro X hp hn
      have hj := Q.product_bound hs hH hl hp hn ha hw hC hg hs₁ (0 : BMS.Field σ hσ X)
        (hstable hstar hs₁ hstar' _) hB hs₂ (by simpa using hb.le)
      refine hj.trans (ENNReal.ofReal_le_ofReal ?_)
      have hv := quartic_nonneg H ∅ (0 : BMS.Field σ hσ X)
      refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv))).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left hU.le) hf.le) (by positivity)
    · intro X hn
      simp [F,Q.weighted_zero hn,BMS.Order.zeroFieldNorm,QEstimate.jet_zero]

end
end ConformalQFT.Lattice.Mesh
