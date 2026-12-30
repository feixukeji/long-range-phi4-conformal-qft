import ConformalPhi4.Limit.SeedJet

/-! 真空一阶导数为零，故比值的二阶导数正好给出所需的相减。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Jet

lemma complex_twice {f : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t)
    (h₂ : DifferentiableAt ℝ (deriv f) 0) :
    let F := fun t => (f t : ℂ)
    D2at F 0 ∧ deriv (deriv F) 0 = Complex.ofReal (deriv (deriv f) 0) := by
  intro F
  have he : deriv F =ᶠ[𝓝 0] fun t => Complex.ofReal (deriv f t) :=
    h.mono fun _ ht => ht.hasDerivAt.ofReal_comp.deriv
  have h' := h₂.hasDerivAt.ofReal_comp.congr_of_eventuallyEq he
  exact ⟨⟨h.mono (fun _ ht => ht.hasDerivAt.ofReal_comp.differentiableAt),h'.differentiableAt⟩,h'.deriv⟩

def jetQuotient (x : ℝ) (a b c : ℂ) := (x:ℂ)^2 + (2*x*b+c)/a

lemma ratio_calculus {F G S : ℝ → ℂ} {x : ℝ} {c : ℂ}
    (hg : D2at G 0) (hs : D2at S 0) (h₀ : G 0 ≠ 0) (h₁ : F 0 ≠ 0) (hG : deriv G 0 = 0)
    (he : ∀ t : ℝ, F t / G t = c * (Complex.exp ((t*x:ℝ):ℂ) * S t)) :
    deriv (deriv F) 0 / F 0 - deriv (deriv G) 0 / G 0 =
      jetQuotient x (S 0) (deriv S 0) (deriv (deriv S) 0) := by
  let p := fun t : ℝ => ((t*x:ℝ):ℂ)
  have hp (t : ℝ) : HasDerivAt p (x:ℂ) t := by
    simpa [p] using ((hasDerivAt_id' t).mul_const x).ofReal_comp
  have hp' : deriv p = fun _ => (x:ℂ) := funext fun t => (hp t).deriv
  have hu : D2at p 0 :=
    ⟨Eventually.of_forall fun t => (hp t).differentiableAt,by rw [hp']; exact differentiableAt_const _⟩
  have e : F =ᶠ[𝓝 0] fun t => c * (Complex.exp (p t) * S t) * G t := by
    filter_upwards [hg.diff.continuousAt.eventually_ne h₀] with t ht
    exact (div_eq_iff ht).mp (he t)
  have h : F 0 = c * S 0 * G 0 := by simpa [p] using e.eq_of_nhds
  have ha := right_ne_zero_of_mul (left_ne_zero_of_mul (h.symm.trans_ne h₁))
  have hc := left_ne_zero_of_mul (left_ne_zero_of_mul (h.symm.trans_ne h₁))
  rw [e.deriv.deriv_eq,deriv2_mul ((d2at_const c 0).mul (hu.cexp.mul hs)) hg,hG,
    deriv2_mul (d2at_const c 0) (hu.cexp.mul hs),deriv2_mul hu.cexp hs,
    deriv2_cexp hu,deriv_cexp hu,hp',show p 0 = 0 by simp [p],h,jetQuotient]
  simp only [deriv_const',deriv_const,Complex.exp_zero]
  field_simp
  ring

variable {D : DCutoff} {Δ g μ : ℝ} {γ : Measure Sm} {L n m q : ℕ} {f : Test} {k : Sm}

lemma weight_twice (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : D.Gaussian Δ L (n+m) q γ) (hf : HasCompactSupport f) (hk : Cs k) (μ : ℝ) :
    let F := moved γ (weightAt D Δ g μ L n m f q) k
    D2at (fun t => (F t : ℂ)) 0 ∧
      deriv (deriv (fun t => (F t : ℂ))) 0 = Complex.ofReal (deriv (deriv F) 0) := by
  have := law.1
  obtain ⟨C,_,hC⟩ := gaussian_GF hL hd law
  have h := moved_twice hC (bareSource_BC (pow_pos (by exact_mod_cast hL : (0:ℝ)<L) n) Δ hf)
    (cellWeight_bc (side_positive hL (n+m) q)) (cellWeight_nonneg _) hg μ (D.P Δ 0 1 0) hk
  have e : Ward1.Gf (bareSource ((L:ℝ)^n) Δ f) (cellWeight (side L (n+m) q)) g μ (D.P Δ 0 1 0)
      = weightAt D Δ g μ L n m f q := funext (Gf_cell D Δ g μ _ _)
  dsimp only at h
  rw [e] at h
  exact complex_twice h.1 h.2.2.differentiableAt

lemma vacuum_even (law : D.Gaussian Δ L (n+m) q γ) (g μ : ℝ) (k : Sm) (t : ℝ) :
    moved γ (weightAt D Δ g μ L n m 0 q) k (-t) =
      moved γ (weightAt D Δ g μ L n m 0 q) k t := by
  let W := weightAt D Δ g μ L n m 0 q
  have hm : Measurable (fun φ => W (φ+(-t) • k)) := by
    simp only [W,weightAt_zero]
    exact ((D.measurable_V ..).neg.exp.comp (measurable_add_const _))
  have h := integral_map (μ := γ) (show Measurable (fun φ : Sm => -φ) from measurable_neg).aemeasurable
    hm.aestronglyMeasurable
  rw [gaussian_even law] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun φ => ?_))
  have he : -φ + (-t) • k = -(φ + t • k) := by rw [show (-t) • k = -(t • k) by ext; exact neg_mul _ _,neg_add]
  simp only [he,W,weightAt_zero,V_even]

theorem ratio_factor {S : ℝ → ℂ} {a : ℂ} {x : ℝ}
    (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g) (law : D.Gaussian Δ L (n+m) q γ)
    (hf : HasCompactSupport f) (hk : Cs k) (hs : D2at S 0)
    (he : ∀ t, shiftRatio γ (weightAt D Δ g μ L n m f q) (weightAt D Δ g μ L n m 0 q) k t =
      a * (Complex.exp ((t*x:ℝ):ℂ) * S t)) :
    ((secondRatio γ (weightAt D Δ g μ L n m f q) k -
      secondRatio γ (weightAt D Δ g μ L n m 0 q) k : ℝ) : ℂ) =
      jetQuotient x (S 0) (deriv S 0) (deriv (deriv S) 0) := by
  have := law.1
  let W := weightAt D Δ g μ L n m
  have hz (v : Test) (hv : HasCompactSupport v) : (moved γ (W v q) k 0 : ℂ) ≠ 0 := by
    rw [moved,zero_smul]
    simp only [add_zero]
    exact Complex.ofReal_ne_zero.mpr (integral_exp_pos
      (weight_int (γ := fun _ => γ) (n := n) (m := m) hL hg law hv μ)).ne'
  have h₀ := weight_twice hL hd hg law (f := 0) HasCompactSupport.zero hk μ
  have h₁ := weight_twice hL hd hg law hf hk μ
  have hG : deriv (fun t => (moved γ (W 0 q) k t : ℂ)) 0 = 0 :=
    even_deriv_zero fun t => congrArg Complex.ofReal (vacuum_even law g μ k t)
  have H := ratio_calculus (F := fun t => Complex.ofReal (moved γ (weightAt D Δ g μ L n m f q) k t)) (x := x) (c := a) h₀.1 hs (hz 0 HasCompactSupport.zero) (hz f hf) hG he
  rw [h₀.2,h₁.2] at H
  simp only [secondRatio,Complex.ofReal_sub,Complex.ofReal_div]; exact H

end
end ConformalPhi4.Limit
