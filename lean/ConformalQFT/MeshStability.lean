import ConformalQFT.MeshPotential

/-! Stability of the mesh potential. Each retained sample carries weight
`H⁻³`, and only blocks containing such samples contribute to the loss. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ENNReal ContDiff

open private PotentialEstimate.W PotentialEstimate.W_eq PotentialEstimate.W_smooth
  PotentialEstimate.cost PotentialEstimate.scalar PotentialEstimate.coeff
  PotentialEstimate.exp_jet PotentialEstimate.scale PotentialEstimate.scale_one
  PotentialEstimate.absorb from ConformalPhi4.BMS.Potential

noncomputable section

section Finite

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι] {g m : ℂ} {b d B K h w : ℝ}

/-- A linear sample contributes one factor of its value on each direction. -/
private lemma sample_deriv {f : ℝ → ℂ} {j : ℕ} (hf : ContDiff ℝ j f)
    (hw : 0 ≤ w) (T : V →L[ℝ] ℝ) (φ : V) (v : Fin j → V) (hv : ∀ i, |T (v i)| ≤ 1) :
    ‖iteratedFDeriv ℝ j (w • (f ∘ T)) φ v‖ ≤ w * ‖iteratedDeriv j f (T φ)‖ := by
  rw [iteratedFDeriv_const_smul_apply (hf.comp T.contDiff).contDiffAt,
    _root_.smul_apply, T.iteratedFDeriv_comp_right hf φ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, norm_smul, Real.norm_of_nonneg hw,
    norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hv i))) hw

private lemma finite_action (p : Seminorm ℝ V) (T : ι → V →L[ℝ] ℝ)
    (hT : ∀ i ψ, |T i ψ| ≤ p ψ) (hw : 0 ≤ w) {N : ℕ} (hN : (∑ _ : ι, w) ≤ (N:ℝ))
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hr : d / 2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B)
    (hh : 0 ≤ h) (hdK : d * K^4 ≤ 1) (hhK : d * (K*h)^4 ≤ 1) (φ : V) :
    let f := fun ψ : V => ∑ i, (w • (PotentialEstimate.W g m b ∘ T i)) ψ
    let Q := ∑ i, w * (T i φ)^4
    let a := PotentialEstimate.cost B * (d * Q + N) / K
    (∀ j : ℕ, ContDiff ℝ j f) ∧ (f φ).re + d/2 * Q ≤ a ∧
      ∀ j, 0 < j → PotentialEstimate.coeff p h f φ j ≤ ENNReal.ofReal a := by
  let F (i : ι) := w • (PotentialEstimate.W g m b ∘ T i)
  have hs (j : ℕ) (i : ι) : ContDiff ℝ j (F i) :=
    contDiff_const.smul ((PotentialEstimate.W_smooth g m b j).comp (T i).contDiff)
  have hK' := zero_lt_one.trans_le hK
  have hW := PotentialEstimate.scalar hB hK hd hr hg hm hb hh hdK hhK
  let err (i : ι) := w * (PotentialEstimate.cost B * (d * (T i φ)^4 + 1))
  have he : (∑ i, err i) ≤ PotentialEstimate.cost B * (d * (∑ i, w * (T i φ)^4) + N) := by
    calc
      _ = ∑ i, PotentialEstimate.cost B * (d * (w * (T i φ)^4) + w) :=
        Finset.sum_congr rfl fun i _ => by unfold err; ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hN)
          (by unfold PotentialEstimate.cost; positivity)
  dsimp only
  refine ⟨fun j => ContDiff.sum fun i _ => hs j i, ?_, ?_⟩
  · rw [le_div_iff₀' hK', Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ?_).trans he
    simp only [Pi.smul_apply, Function.comp_apply, Complex.real_smul, Complex.re_ofReal_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hW (T i φ)).1 hw)
    ring
  · intro j hj
    unfold PotentialEstimate.coeff jetCoeff sharp
    rw [ENNReal.mul_iSup]
    refine iSup_le fun v => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hh _)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀' hK', ← mul_assoc,
      iteratedFDeriv_fun_sum_apply (f := F) (fun i _ => (hs j i).contDiffAt), _root_.sum_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ?_).trans he
    have hder := sample_deriv (PotentialEstimate.W_smooth g m b j) hw (T i) φ
      (fun r => (v r).val) (fun r => (hT i _).trans (v r).property)
    refine (mul_le_mul_of_nonneg_left hder (by positivity : 0 ≤ K * h^j)).trans ?_
    rw [mul_left_comm (K * h^j) w]
    exact mul_le_mul_of_nonneg_left ((hW (T i φ)).2 j hj) hw

/-- Exponentiate the finite-sum estimates at the same radius as the
continuum estimate. The scalar loss is uniform in the number of samples. -/
private lemma finite_stable (n : ℕ) (p : Seminorm ℝ V) (T : ι → V →L[ℝ] ℝ)
    (hT : ∀ i ψ, |T i ψ| ≤ p ψ) (hw : 0 ≤ w) {N : ℕ} (hN : (∑ _ : ι, w) ≤ (N:ℝ))
    (hB : 1 ≤ B) (hd : 0 < d) (hd' : d ≤ (PotentialEstimate.scale n B)⁻¹^4)
    (hr : d / 2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B)
    (hh : 0 < h) (hh' : d * h^4 ≤ (PotentialEstimate.scale n B)⁻¹^4)
    (φ : V) {f : V → ℂ} {Q : ℝ}
    (hf : f = fun ψ => ∑ i, (w • (PotentialEstimate.W g m b ∘ T i)) ψ)
    (hQ : Q = ∑ i, w * (T i φ)^4) :
    (∑ j ∈ Finset.range (n+1), ENNReal.ofReal (h^j / j.factorial) *
      jetCoeff p (fun ψ => Complex.exp (f ψ)) φ j) ≤
      ENNReal.ofReal (2 ^ N * Real.exp (-(d/4) * Q)) := by
  let K := PotentialEstimate.scale n B
  have hK : 1 ≤ K := PotentialEstimate.scale_one n hB
  have hp := zero_lt_one.trans_le hK
  have aux {r : ℝ} (hu : r ≤ K⁻¹^4) : r * K^4 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ K^4)).trans_eq ?_
    rw [← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]
  have hhK : d * (K*h)^4 ≤ 1 := by
    rw [mul_pow, mul_comm (K^4), ← mul_assoc]
    exact aux hh'
  obtain ⟨hs,h₀,hj⟩ := finite_action p T hT hw hN hB hK hd.le hr hg hm hb hh.le
    (aux hd') hhK φ
  have ha : 0 ≤ PotentialEstimate.cost B * (d * (∑ i, w * (T i φ)^4) + N) / K := by
    unfold PotentialEstimate.cost
    positivity
  rw [hf, hQ]
  exact (PotentialEstimate.exp_jet hh.le ha (hs n) (fun j hj' _ => hj j hj')).trans
    (ENNReal.ofReal_le_ofReal (PotentialEstimate.absorb n N hB h₀))

end Finite

variable {H σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

lemma remaining_le_active (hH : Odd H) (Y : Finset Site) (X : Finset Blk) :
    remaining H Y X ≤ (active H Y X : ℝ) := by
  rw [remaining, Finset.sum_coe_sort X (fun x => ((sampleSet H Y x).card:ℝ)/(H:ℝ)^3),
    active, ← Finset.sum_boole]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with he
  · have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
    rw [div_le_one (by positivity)]
    have hl : (sampleSet H Y x).card ≤ H^3 :=
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (volume hH x.pos)
    exact_mod_cast hl
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero, zero_div]

private abbrev Samples (H : ℕ) (Y : Finset Site) (X : Finset Blk) :=
  Σ x : X, ↥(sampleSet H Y x.val)

private lemma sample_mass (hH : Odd H) (Y : Finset Site) (X : Finset Blk) :
    (∑ _ : Samples H Y X, ((H:ℝ)^3)⁻¹) ≤ (active H Y X : ℝ) := by
  refine le_trans (le_of_eq ?_) (remaining_le_active hH Y X)
  rw [Fintype.sum_sigma, remaining]
  simp [div_eq_mul_inv]

private lemma sample_maps (hH : Odd H) (hs : 4 ≤ σ) (Y : Finset Site) :
    ∃ T : Samples H Y X → BMS.Field σ hσ X →L[ℝ] ℝ,
      (∀ i ψ, |T i ψ| ≤ directionNorm σ hσ X ψ) ∧
      ∀ i ψ, T i ψ = sampleValue H ψ i.1 i.2.val := by
  have hz (i : Samples H Y X) : i.2.val ∈ sites H i.1.val.pos :=
    (Finset.mem_sdiff.mp i.2.property).1
  choose T hT using fun i : Samples H Y X =>
    sampleValue_clm hH hs (hσ := hσ) i.1 (hz i)
  refine ⟨T, fun i ψ => ?_, hT⟩
  rw [hT]
  exact trace_le_direction ψ i.1 (zeroIndex 2) (cb_sub_cube (point_in_cb hH _ (hz i)))

private lemma sample_action {Y : Finset Site}
    {T : Samples H Y X → BMS.Field σ hσ X →L[ℝ] ℝ}
    (hT : ∀ i ψ, T i ψ = sampleValue H ψ i.1 i.2.val) (g m : ℂ) (b : ℝ) :
    (fun ψ : BMS.Field σ hσ X => -meshPotential H Y g m b ψ) =
      fun ψ => ∑ i, (((H:ℝ)^3)⁻¹ • (PotentialEstimate.W g m b ∘ T i)) ψ := by
  funext ψ
  rw [meshPotential, ← Finset.sum_neg_distrib, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort (sampleSet H Y x.val), ← neg_div, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Pi.smul_apply, Function.comp_apply, hT, PotentialEstimate.W_eq, onsite,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    div_eq_inv_mul]

private lemma sample_quartic {Y : Finset Site}
    {T : Samples H Y X → BMS.Field σ hσ X →L[ℝ] ℝ}
    (hT : ∀ i ψ, T i ψ = sampleValue H ψ i.1 i.2.val) (φ : BMS.Field σ hσ X) :
    quartic H Y φ = ∑ i, ((H:ℝ)^3)⁻¹ * (T i φ)^4 := by
  rw [quartic, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort (sampleSet H Y x.val), Finset.sum_div]
  simp only [hT, sampleValue, div_eq_inv_mul]

/-- Mesh B3, with thresholds uniform in the mesh, deleted sites, polymer
and Sobolev order. -/
theorem stable_radius (n : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c₀ > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}, 4 ≤ σ →
    ∀ {H : ℕ}, Odd H → ∀ Y : Finset Site, ∀ (g m : ℂ) (b d h : ℝ), 0 < d → d ≤ d₀ → d / 2 ≤ g.re → ‖g‖ ≤ 3 * d → ‖m‖ ≤ d → |b| ≤ B → 0 < h → d * h ^ 4 ≤ c₀ ^ 4 →
    ∀ φ : BMS.Field σ hσ X, BMS.Order.fieldJet n h (fun ψ => Complex.exp (-meshPotential H Y g m b ψ)) φ ≤ ENNReal.ofReal (2 ^ active H Y X * Real.exp (-(d/4) * quartic H Y φ)) := by
  have hc : 0 < (PotentialEstimate.scale n B)⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans_le (PotentialEstimate.scale_one n hB))
  refine ⟨_, hc, _, pow_pos hc 4, ?_⟩
  intro σ hσ X hs H hH Y g m b d h hd hd' hr hg hm hb hh hh' φ
  obtain ⟨T,hT,he⟩ := sample_maps hH hs (X := X) (hσ := hσ) Y
  exact finite_stable n (directionNorm σ hσ X) T hT (by positivity)
    (sample_mass hH Y X) hB hd hd' hr hg hm hb hh hh' φ
    (sample_action he g m b) (sample_quartic he φ)

end
end ConformalQFT.Lattice.Mesh
