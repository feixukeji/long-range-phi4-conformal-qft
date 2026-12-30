import ConformalQFT.RadialGapTorus

/-! Identification of the normalized moments of the cut and volume laws
by the actual marked representative, tested on separated supports. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Classical
open Limit (weightAt)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r b : ℕ}
    {f : ConformalQFT.Test} {u : Fin r → ConformalQFT.Test} {δ R M K : ℝ}
local notation "Δ" => scalingDimension ε

lemma cut_ratio (d : Limit.PointCase F U ν) (n k l q : ℕ) (u : Fin r → ConformalQFT.Test)
    (hf : HasCompactSupport f) :
    normalized (d.data.cut (n+k) l q) (scaledTests Δ (k*Real.log P.L) u) f =
      Limit.avg (d.data.gaussian (n+k) l q) (weightAt D Δ g m P.L (n+k) l f q)
        (fun φ => ∫ x, weight u x * Point.fields Δ ((P.L:ℝ)^n) x φ) := by
  let γ := d.data.gaussian (n+k) l q
  let Λ := (P.L:ℝ)^(n+k)
  let V := fun φ => -D.V Δ g m (DCutoff.side P.L (n+k+l) q) φ
  let W := weightAt D Δ g m P.L (n+k) l f q
  let h := scaledTests Δ (k*Real.log P.L) u
  let Y := fun φ => ∫ x, weight u x * Point.fields Δ ((P.L:ℝ)^n) x φ
  let j := bareSource Λ Δ f
  let Z := ∫ φ, Real.exp (V φ) ∂γ
  have law := d.data.law (n+k) l q
  have := law.1
  have hz : Z ≠ 0 := (integral_exp_pos (D.integrable_density d.positive Δ m _)).ne'
  have hden : Abstract.lap (d.data.cut (n+k) l q) f = (∫ φ, W φ ∂γ)/Z :=
    (cut_laplace P.odd.pos d.positive (d.data.witness (n+k) l q) law hf).2
  rw [normalized,hden]
  obtain ⟨γ',T,hγ,hT,he,_,_,hv⟩ := d.data.witness (n+k) l q
  have hγ' : γ' = γ := hγ.unique law
  subst γ'
  have hm : Measurable (fun φ => poly (scaledTests Δ (k*Real.log P.L) u) φ * Real.exp (φ f)) :=
    ((continuous_poly h).mul (FieldBorel.cont_ev f).rexp).measurable
  have hΛ : 0 < Λ := scale_pos A _
  have he' : (fun φ => poly h (T φ) * Real.exp (T φ f)) =ᵐ[γ.tilted V]
      fun φ => Y φ * Real.exp (FluctuationLaw.smearSource j φ) := by
    filter_upwards [(tilted_absolutelyContinuous γ V).ae_le he] with φ hφ
    have hu (i) : T φ (h i) = ∫ x, ((P.L:ℝ)^n)^Δ * eval φ ((P.L:ℝ)^n • x) * u i x := by
      rw [hφ]
      change (∫ x, Λ^Δ * eval φ (Λ • x) * Abstract.scale Δ (-(k*Real.log P.L)) (u i) x) = _
      rw [rescale_integral hΛ,show Λ * Real.exp (-(k*Real.log P.L)) = _ from time_scale P n k]
    have ht : T φ f = FluctuationLaw.smearSource j φ := (hφ f).trans (bareSource_smear hΛ Δ f φ).symm
    change poly h (T φ) * _ = _
    rw [ht,poly]
    simp_rw [hu]
    rw [← integral_fin_nat_prod_volume_eq_prod
      (fun i x => ((P.L:ℝ)^n)^Δ * eval φ ((P.L:ℝ)^n • x) * u i x)]
    exact congrArg (· * Real.exp _) (integral_congr_ae (ae_of_all _ fun x => by
      simp only [weight,Point.fields,prod_mul_distrib]; ring))
  rw [Radial.mixed,hv,integral_map hT.aemeasurable hm.aestronglyMeasurable,integral_congr_ae he',
    integral_tilted]
  have h₁ (φ) : W φ = Real.exp (V φ) * Real.exp (FluctuationLaw.smearSource j φ) :=
    Real.exp_add ..
  change (∫ φ, Real.exp (V φ)/Z * (Y φ * Real.exp (FluctuationLaw.smearSource j φ)) ∂γ) /
    ((∫ φ, W φ ∂γ) / Z) = Limit.avg γ W Y
  have h₂ (φ) : Real.exp (V φ)/Z * (Y φ * Real.exp (FluctuationLaw.smearSource j φ)) =
      W φ * Y φ / Z := by rw [h₁]; ring
  simp_rw [h₂,integral_div]
  exact div_div_div_cancel_right₀ hz _ _

lemma cut_integral (d : Limit.PointCase F U ν) (n k l q : ℕ) (hr : 0 < r)
    (u : Fin r → ConformalQFT.Test) (hf : HasCompactSupport f) :
    normalized (d.data.cut (n+k) l q) (scaledTests Δ (k*Real.log P.L) u) f =
      ∫ x, weight u x * tiltedPoint d.data n k l x f q := by
  have := (d.data.law (n+k) l q).1
  obtain ⟨H,_,hh⟩ := tilted_size d n k l hr hf
  rw [cut_ratio d n k l q u hf]
  exact Limit.avg_spatial (Point.fields_meas r Δ ((P.L:ℝ)^n))
    (Limit.weightAt_meas D Δ g m P.odd.pos (n+k) l hf q)
    (weight_meas u) (weight_int u) (fun x => field_int d n k l q x hf) (hh q)

def Window (δ : ℝ) (u : Fin r → ConformalQFT.Test) :=
  Compact u ∧ ∀ x, weight u x ≠ 0 → Inside δ x

def localPoint (d : Limit.LimitData A g m ν) (n k l : ℕ) (x : Fin r → R3)
    (f : ConformalQFT.Test) := limUnder atTop (tiltedPoint d n k l x f)

lemma local_formula (d : Limit.PointCase F U ν) (V : Point.Paths F K) (hδ : 0 < δ)
    (hr : 0 < r) (n k l : ℕ) (hn : 4 < δ * (P.L:ℝ)^n) {x : Fin r → R3} (hx : Inside δ x) :
    ∃ v : A.RealV, Anchored.size v.val ≤ bareCost U C ε K δ r ∧
      ∃ c : ℝ, ∀ {R M : ℝ} {b : ℕ} {f : ConformalQFT.Test}, Initial.BoundedTest R M f →
        R+2 ≤ (b:ℝ) →
        Tendsto (tiltedPoint d.data n k l x f) atTop
          (𝓝 (response A g m (n+k) l b (evolved F n v k) f + c)) := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨v,w,hv,hw,hp⟩ := bare_carried d V hδ hr n k hn hx
  rw [Nat.zero_add] at hw
  rw [Nat.zero_add] at hp
  exact ⟨v,hv,Frame.finalValue A g m (n+k) l 0 (evolved F n v k).val.val,
    fun hf hb => tilted_limit d l hf hb hw hp⟩

lemma volume_integral (d : Limit.PointCase F U ν) (V : Point.Paths F K) (hδ : 0 < δ)
    (hr : 0 < r) (n k l : ℕ) (hn : 4 < δ * (P.L:ℝ)^n) (hu : Window δ u)
    (hf : HasCompactSupport f) :
    Integrable (fun x => weight u x * localPoint d.data n k l x f) ∧
    normalized (d.data.vol (n+k) l) (scaledTests Δ (k*Real.log P.L) u) f =
      ∫ x, weight u x * localPoint d.data n k l x f := by
  have hp (q) : IsProbabilityMeasure (d.data.cut (n+k) l q) := by
    obtain ⟨_,_,_,_,_,_,h,_⟩ := d.data.witness (n+k) l q
    exact h
  have := (d.data.first (n+k) l).1
  have h := Limit.cut_moments d.ready.2.2.2.1 F.critical d.positive (d.data.witness (n+k) l)
  have ht := normalized_limit h (d.data.first (n+k) l).2 (hu.1.scale Δ (-(k*Real.log P.L))) hf
  have ht' := ht.congr fun q => cut_integral d n k l q hr u hf
  obtain ⟨H,hH,hb⟩ := tilted_bound d n k l hr hf
  let Y := fun q (x : Fin r → R3) => weight u x * tiltedPoint d.data n k l x f q
  let G := fun x => |weight u x| * H
  let Y' := fun x => weight u x * localPoint d.data n k l x f
  have hm (q) : AEStronglyMeasurable (Y q) volume :=
    ((weight_meas u).mul (tilted_meas d n k l r q hf)).aestronglyMeasurable
  have hh (q) (x) : ‖Y q x‖ ≤ G x := by
    rw [Real.norm_eq_abs,show Y q x = _ from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb q x) (abs_nonneg _)
  have he (x) : Tendsto (fun q => Y q x) atTop (𝓝 (Y' x)) := by
    by_cases hx : weight u x = 0
    · simp [Y,Y',hx]
    obtain ⟨_,_,_,hz⟩ := local_formula d V hδ hr n k l hn (hu.2 x hx)
    obtain ⟨R,M,hf'⟩ := Initial.boundedTest_of_compact hf
    obtain ⟨b,hb'⟩ := exists_nat_ge (R+2)
    have hv := hz hf' hb'
    unfold Y Y' localPoint
    rw [hv.limUnder_eq]
    exact hv.const_mul _
  have hi : Integrable G := (weight_int u).abs.mul_const _
  have ha := ae_of_all (volume : Measure (Fin r → R3)) he
  exact ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ha)
    (ae_of_all _ fun x => le_of_tendsto (he x).norm (Eventually.of_forall fun q => hh q x)),
    tendsto_nhds_unique ht' (tendsto_integral_of_dominated_convergence G hm hi
      (fun q => ae_of_all _ (hh q)) ha)⟩

end
end ConformalQFT.Radial.Mark
