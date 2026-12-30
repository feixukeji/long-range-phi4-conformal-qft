import ConformalPhi4.Volume.Split
import ConformalPhi4.Volume.Pair
import ConformalPhi4.Volume.MarkInput

/-! Actual iterated integration and the source carried by the coarse field. -/
open MeasureTheory Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS.FluctuationLaw

variable {L m q : ℕ} {D : DCutoff} {Δ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def integrate (L : ℕ) (Δ : ℝ) (ν : Measure Sm) (H : Sm → E) (φ : Sm) :=
  ∫ ζ, H (blend L 1 Δ (φ,ζ)) ∂ν

/-- ν i is the shell on the torus with i further steps to go. -/
def descend (L : ℕ) (Δ : ℝ) (ν : ℕ → Measure Sm) : ℕ → (Sm → E) → E
  | 0, H => H 0
  | i+1, H => descend L Δ ν i (integrate L Δ (ν i) H)

theorem integrate_all [CompleteSpace E] (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) {ν : ℕ → Measure Sm}
    (hν : ∀ i, ShellLaw D Δ (period L i q) L (ν i)) (m : ℕ)
    {γ : Measure Sm} (hγ : D.Gaussian Δ L m q γ) {H : Sm → E} (hi : Integrable H γ) :
    (∫ φ, H φ ∂γ) = descend L Δ ν m H := by
  induction m generalizing H γ with
  | zero =>
    let _ := sm_singletons
    rw [hγ.unique (empty_band _ _ _ _),integral_dirac,descend]
  | succ i ih =>
    obtain ⟨μ,hμ⟩ := D.exists_gaussian Δ hL i q
    have hg : D.Gaussian Δ L (1+i) q γ := by rwa [add_comm]
    have := hμ.1
    have := (hν i).1
    rw [integral_split hL hd hg hμ (hν i) hi,descend]
    apply ih hμ
    rw [gaussian_split hL hd hg hμ (hν i)] at hi
    exact (hi.comp_measurable (blend_measurable L 1 Δ)).integral_prod_left

/-- With no source this applies directly to the bare weight of IsCut. -/
theorem partition (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) {ν : ℕ → Measure Sm}
    (hν : ∀ i, ShellLaw D Δ (period L i q) L (ν i)) {γ : Measure Sm}
    (hγ : D.Gaussian Δ L m q γ) {g : ℝ} (hg : 0 < g) (b : ℝ) :
    let H := fun φ => Real.exp (-D.V Δ g b (DCutoff.side L m q) φ)
    (∫ φ, H φ ∂γ) = descend L Δ ν m H := by
  have := hγ.1
  exact integrate_all hL hd hν m hγ (D.integrable_density hg Δ b _)

def nextSource (t Δ : ℝ) (j : E3 → ℝ) (x : E3) := t^(3-Δ) * j (t • x)

variable {j : E3 → ℝ} {t : ℝ}

theorem nextSource_BC (ht : 0 < t) (Δ : ℝ) (hj : Ward1.BC j) :
    Ward1.BC (nextSource t Δ j) := by
  apply Ward1.BC.const_mul (w := fun x => j (t • x))
  obtain ⟨M,hM⟩ := hj.bd
  obtain ⟨R,hR⟩ := hj.supp
  refine ⟨hj.meas.comp (show Measurable (fun x : E3 => t • x) by fun_prop),⟨M,fun _ => hM _⟩,
    ⟨R/t,fun x hx => hR _ ?_⟩⟩
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_comm]
  exact (div_lt_iff₀ ht).mp hx

lemma scale_mass (ht : 0 < t) (Δ : ℝ) (j : E3 → ℝ) :
    mass (nextSource t Δ j) = t^(-Δ) * mass j := by
  simp only [mass,nextSource,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _)]
  rw [integral_const_mul,Measure.integral_comp_smul volume (fun x => |j x|) t,
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,
    Real.rpow_sub ht,Real.rpow_neg ht.le,Real.rpow_ofNat]
  field_simp

theorem smear_coarse (ht : 0 < t) (Δ : ℝ) (j : E3 → ℝ) (φ : Sm) :
    smearSource j (scl (t^(-Δ)) t⁻¹ φ) = smearSource (nextSource t Δ j) φ := by
  let f := fun x => j x * (φ : E3 → ℝ) (t⁻¹ • x)
  have he (x) : j x * (scl (t^(-Δ)) t⁻¹ φ : E3 → ℝ) x = t^(-Δ) * f x := by
    rw [scl_apply,mul_left_comm]
  have he' (x) : nextSource t Δ j x * (φ : E3 → ℝ) x = t^(3-Δ) * f (t • x) := by
    rw [nextSource,mul_assoc]; unfold f; rw [inv_smul_smul₀ ht.ne']
  unfold smearSource
  simp_rw [he,he']
  rw [integral_const_mul,integral_const_mul,Measure.integral_comp_smul volume f t,
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,
    Real.rpow_sub ht,Real.rpow_neg ht.le,Real.rpow_ofNat]
  field_simp

theorem smear_blend (hL : 1 ≤ L) (Δ : ℝ) (hj : Ward1.BC j) (φ ζ : Sm) :
    smearSource j (blend L 1 Δ (φ,ζ)) =
      smearSource (nextSource L Δ j) φ + smearSource j ζ := by
  have ht : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [← smear_coarse ht,blend,pow_one]
  generalize scl _ _ φ = ψ
  unfold smearSource
  change (∫ x, j x * ((ψ : E3 → ℝ) x + (ζ : E3 → ℝ) x)) = _
  simp_rw [mul_add]
  exact integral_add (hj.mul_cont (sm_cont ψ)).integrable (hj.mul_cont (sm_cont ζ)).integrable

theorem source_step {a : ℕ} [NeZero a] [NeZero L] {γ : Measure Sm}
    (ha : 3 ≤ a) (hL : 1 < L) (law : ShellLaw D Δ a L γ)
    {s : Slice a L} (hp : ∀ i : Site (a*L), s.p i ∈ localRing L {parent a L i})
    {K k : Pol (a*L) (Sm → ℂ)} {x : Site (a*L)}
    (h : s.Admissible γ K) (hk : At x k) (hj : Ward1.BC j) (φ : Sm)
    (h' : s.Admissible γ (K + fun X ζ => Complex.exp
      (smearSource j ζ - (ProbabilityTheory.variance (smearSource j) γ : ℂ)/2) * k X ζ)) :
    let b : ℂ := (ProbabilityTheory.variance (smearSource j) γ : ℂ)/2
    let w := fun X ζ => Complex.exp ((smearSource j ζ : ℂ)-b) * k X ζ
    (∫ ζ, Complex.exp (smearSource j (blend L 1 Δ (φ,ζ)) : ℂ) * Marked s.fine K k ζ ∂γ) =
      Complex.exp (smearSource (nextSource L Δ j) φ : ℂ) * Complex.exp b *
      s.total * Marked s.coarse (s.output γ K) (s.linear γ K w) := by
  intro b w
  simp_rw [smear_blend hL.le Δ hj,Complex.ofReal_add,Complex.exp_add,mul_assoc]
  rw [integral_const_mul,s.step_source ha hL law hp h hk j h']

end
end ConformalPhi4.Volume
