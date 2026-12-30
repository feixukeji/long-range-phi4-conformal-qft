import ConformalQFT.TwistedMass

/-! Read the scalar coefficient at the last level. The terminal
smallness condition is independent of the initial source. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos

private lemma terminal_error {P : Measure Sm} {Z W : Sm → ℂ} {f : Sm → ℝ}
    {r c : ℂ} {b d : ℝ} (hz : Integrable Z P) (hl : 1/2 ≤ (∫ φ, Z φ ∂P).re)
    (hw : Integrable (fun φ => (Real.exp (f φ):ℂ) * W φ) P)
    (he : Integrable (fun φ => (↑(Real.exp (f φ)-1):ℂ) * Z φ) P)
    (hw' : ‖∫ φ, (Real.exp (f φ):ℂ) * W φ ∂P‖ ≤ b)
    (he' : ‖∫ φ, (↑(Real.exp (f φ)-1):ℂ) * Z φ ∂P‖ ≤ d)
    (hr : reads P Z (fun φ => (Real.exp (f φ):ℂ) * (c * Z φ + W φ)) r) :
    ‖r-c‖ ≤ 2 * (b + ‖c‖*d) := by
  let m := ∫ φ, Z φ ∂P
  have hm : 1/2 ≤ ‖m‖ := hl.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  let V := fun φ => (Real.exp (f φ):ℂ) * W φ
  let E := fun φ => (↑(Real.exp (f φ)-1):ℂ) * Z φ
  have eq : (fun φ => (Real.exp (f φ):ℂ) * (c * Z φ + W φ)) =
      fun φ => V φ + c * E φ + c * Z φ := by
    funext φ
    simp only [V,E,Complex.ofReal_sub,Complex.ofReal_one]; ring
  have hx : r - c = ((∫ φ, V φ ∂P) + c * ∫ φ, E φ ∂P) / m := by
    rw [hr.2.2.2,eq]
    erw [integral_add (hw.add (he.const_mul c)) (hz.const_mul c),integral_add hw (he.const_mul c),
      integral_const_mul,integral_const_mul,add_div,mul_div_cancel_right₀ _ hr.2.2.1,add_sub_cancel_right]
  rw [hx,norm_div]
  refine (div_le_div₀ (c := b + ‖c‖*d) ?_ ?_ (by norm_num : (0:ℝ) < 1/2) hm).trans_eq (by ring)
  · exact add_nonneg ((norm_nonneg _).trans hw') (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans he'))
  refine (norm_add_le ..).trans (add_le_add hw' ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left he' (norm_nonneg _)

theorem last_value {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (F : 𝓢(ℝ,ℝ)) {q : ℕ} [NeZero q] (hq : Odd q) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ A ≥ (1:ℝ), ∃ δ > (0:ℝ),
      ∀ M ≥ (0:ℝ), ∃ R > (0:ℝ), ∀ (S : System) [NeZero S.L], S.F = F →
      power S.ε ∈ Ioc (3/4:ℝ) (4/5) → ∀ g m, S.Tuned g m → ∀ k : ℕ,
      let u := S.run g m k
      let P := End.law hs F (power S.ε) hq (S.odd.pow (n := k))
      u.g.re ∈ Ioc 0 δ → |u.m.re| ≤ u.g.re → |C S k 0| ≤ A →
      End.size κ δ (torus hs S g m k hq) →
      ∀ b ≥ (0:ℝ), ∀ (p : PairData q), End.size κ b p.2 →
      ∀ t ∈ Icc (0:ℝ) M, ∀ {B j}, Atomic B j t → ∀ r,
      reads P (gas hs S g m k hq) (value hs S g m k hq j p) r →
      ‖r - p.1‖ ≤ R * (b + ‖p.1‖ * t) := by
  obtain ⟨κ₀,h₀,_,_,h⟩ := End.terminal hs hr F hq
  obtain ⟨D,hD,hD'⟩ := terminal_source (q := q)
  refine ⟨κ₀,h₀,fun κ hk A hA => ?_⟩
  obtain ⟨δ,hδ,ht⟩ := h κ hk A hA
  refine ⟨δ,hδ,fun M hM => ?_⟩
  obtain ⟨R,hR,H⟩ := ht (M*D) (by positivity)
  refine ⟨2*R*(1+D),by positivity,?_⟩
  intro S _ hF he g m hu k u P hg hm hc hT b hb p hp t ht B j hj r hv
  let U := torus hs S g m k hq
  let Z := End.read (depth S k) u.g.re u.m.re (C S k 0) U
  let W := End.insertion (depth S k) u.g.re u.m.re (C S k 0) U p.2
  have hz : gas hs S g m k hq = Z := by
    funext φ; rw [gas,weights_real hu]; rfl
  have hw : marked hs S g m k hq p.2 = W := by
    funext φ; rw [marked,weights_real hu]; rfl
  have heq : value hs S g m k hq j p = fun φ => (Real.exp (j φ):ℂ)*(p.1*Z φ + W φ) := by
    funext φ; rw [value,hz,hw]; rfl
  rw [hz,heq] at hv
  obtain ⟨hi,hlo,hread⟩ := (H _ he (H := depth S k) S.odd.pow).2.2 _ hg _ _ hm hc U hT
  obtain ⟨hi₁,hi₂,h₁,h₂⟩ := hread b hb p.2 hp j hj.meas (t*D)
    ⟨mul_nonneg ht.1 hD.le,mul_le_mul_of_nonneg_right ht.2 hD.le⟩ (hD' hj)
  refine (terminal_error hi hlo hi₁ hi₂ h₁ h₂ hv).trans ?_
  have ht' := ht.1
  have hn : 0 ≤ ‖p.1‖ := norm_nonneg _
  linarith only [show 0 ≤ R*D*b by positivity,show 0 ≤ R*‖p.1‖*t by positivity]

end
end ConformalQFT.Lattice.Mesh.Quotient
