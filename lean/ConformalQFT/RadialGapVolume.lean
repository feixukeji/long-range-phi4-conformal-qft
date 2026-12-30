import ConformalQFT.RadialGapBare

/-! Passage to infinite volume for the tilted expectation, with the two
cutoffs still present. The lower cutoff of the test is n+k; the product
of fields is recorded at n. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r b : ℕ} {a R M : ℝ}
    {f : ConformalQFT.Test} {x : Fin r → R3}
local notation "Δ" => scalingDimension ε

section
variable [NeZero P.L]

lemma Pass.front {I O : Cylinder} (h : Pass A g m 0 n I O) :
    ∃ I' O', Front A g m n I' O' ∧ (∀ᶠ a in atTop, ∀ [NeZero a], I' a = I a) ∧
      ∀ᶠ a in atTop, ∀ [NeZero a], O' a = O a := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  let I' : Cylinder := fun a _ => if sideAt P.L u n ≤ a then I a else 0
  let O' : Cylinder := fun a _ => if u+3 ≤ a then O a else 0
  refine ⟨I',O',?_,(eventually_ge_atTop _).mono (fun a ha _ => if_pos ha),
    (eventually_ge_atTop _).mono (fun a ha _ => if_pos ha)⟩
  intro q _ φ hp
  unfold early
  have he : sideAt P.L u n ≤ sideAt P.L q n ↔ u+3 ≤ q+3 := by
    rw [sideAt_eq,sideAt_eq,period,period,mul_le_mul_iff_left₀ (pow_pos P.odd.pos n)]
  by_cases hq : u+3 ≤ q+3
  · simp only [I',O',if_pos hq,if_pos (he.mpr hq)]
    exact hu q (by omega) φ hp
  simp only [I',O',if_neg hq,if_neg (mt he.mp hq),Pi.zero_apply,mul_zero]
  simpa using (Route.finset (A := A) (q := q) (k := n) (s := (∅ : Finset ℕ))
    (f := fun _ _ => 0) (z := fun _ => 0) (by simp))

lemma Pass.limit {I O : Cylinder} (h : Pass A g m 0 n I O) (d : Limit.PointCase F U ν)
    (hf : HasCompactSupport f) {H : Sm}
    (hs : Limit.IsShift D Δ ((P.L:ℝ)^n) f H) (hh : CompactPath H)
    {W : ℕ → Sm → ℂ} (hi : ∀ q, Integrable (W q) (d.data.gaussian n l q))
    (hw : ∀ q φ, W q φ = sourced A n f I (wide P.L q n l) φ)
    {z : ℂ} (ht : Tendsto (after A g m n l hh (f ∘ euclid) O) atTop (𝓝 z)) :
    Tendsto (fun q => (∫ φ, W q φ ∂d.data.gaussian n l q) /
      (∫ φ, Real.exp (-D.V Δ g m (DCutoff.side P.L (n+l) q) φ) ∂d.data.gaussian n l q : ℝ))
      atTop (𝓝 (leading A n f * z)) := by
  obtain ⟨I',O',hr,hi',ho'⟩ := h.front
  have hu : Tendsto (fun q => wide P.L q n l) atTop atTop :=
    tendsto_atTop_mono (fun q => (Nat.le_add_right q 3).trans (wide_ge (P := P) P.odd.pos q n l))
      tendsto_id
  refine hr.limit d.ready.1 d.ready.2.2.1 F.critical d.positive hf hs hh (d.data.law n l)
    (Eventually.of_forall hi) ?_ (ht.congr' ?_)
  · filter_upwards [hu.eventually hi'] with q hq φ _
    rw [hw,sourced,sourced,hq]
  filter_upwards [(side_tends P l).eventually ho'] with q hq
  rw [after,after,hq]

end

def tiltedPoint (d : Limit.LimitData A g m ν) (n k l : ℕ) (x : Fin r → R3)
    (f : ConformalQFT.Test) :=
  Limit.sample (d.gaussian (n+k) l) (Limit.weightAt D (scalingDimension ε) g m P.L (n+k) l f)
    (Point.fields (scalingDimension ε) ((P.L:ℝ)^n) x)

lemma field_int (d : Limit.PointCase F U ν) (n k l q : ℕ) (x : Fin r → R3)
    (hf : HasCompactSupport f) :
    Integrable (fun φ => Limit.weightAt D Δ g m P.L (n+k) l f q φ *
      Point.fields Δ ((P.L:ℝ)^n) x φ) (d.data.gaussian (n+k) l q) := by
  have law := d.data.law (n+k) l q
  have := law.1
  obtain ⟨_,_,hG⟩ := Limit.gaussian_GF P.odd.pos (Initial.dim_lower A) law
  have h := Limit.product_int (Limit.weight_um P.odd.pos d.positive law hG hf m) hG.um
    (fun i => Limit.barePoint ((P.L:ℝ)^n) (x i))
  have he (φ : Sm) : Point.fields Δ ((P.L:ℝ)^n) x φ = Point.normalization P ε n r *
      Limit.productAt (fun i => Limit.barePoint ((P.L:ℝ)^n) (x i)) φ := by
    rw [Point.fields,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]; rfl
  simp_rw [he,mul_left_comm _ (Point.normalization P ε n r)]
  exact h.const_mul _

lemma tilted_limit (d : Limit.PointCase F U ν) (l : ℕ)
    (hf : Initial.BoundedTest R M f) (hr : R+2 ≤ (b:ℝ))
    {w : Sequence} {v : A.RealV} (hw : BeforeShift A {Δ₀} w v.val.val)
    [NeZero P.L] (hp : Pass A g m 0 (n+k) (bare A g m n x) (insertF A g m (n+k) w)) :
    Tendsto (tiltedPoint d.data n k l x f) atTop
      (𝓝 (response A g m (n+k) l b v f + Frame.finalValue A g m (n+k) l 0 v.val.val)) := by
  let z := n+k
  let X := Initial.boxAt 0 b
  let H := Initial.offset A z f
  let W := Limit.weightAt D Δ g m P.L z l f
  let γ := d.data.gaussian z l
  let Y := Point.fields Δ ((P.L:ℝ)^n) x
  let Z := fun q => ∫ φ, Real.exp (-D.V Δ g m (DCutoff.side P.L (z+l) q) φ) ∂γ q
  have h₀ (q) : Z q ≠ 0 := by
    have := (d.data.law z l q).1
    exact (integral_exp_pos (D.integrable_density d.positive Δ m _)).ne'
  have hx := Initial.boxAt_poly P.odd.pos 0 b
  have hen : Limit.Encloses X f := (show Initial.TestAt 0 R M f from hf).encloses hr
  have hs : Limit.IsShift D Δ ((P.L:ℝ)^z) f H :=
    Initial.H_shift D (Initial.dim_lower A) P.L1.le z f
  have hh := confined_shift A hen hs
  have ht := after_pair d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical z l hx hh
    (located_test hf.compact hen) hw
  have hn := hp.limit d hf.compact hs hh.compact
    (W := fun q φ => ((W q φ * Y φ : ℝ):ℂ)) (fun q => (field_int d n k l q x hf.compact).ofReal)
    (fun q φ => by
      rw [Complex.ofReal_mul,show (W q φ : ℂ) = _ from gibbs_bulk A g m z l q f φ,
        sourced,sourced,bulkF_zero,bare]
      unfold Y
      ring) ht
  rw [leading_eq A z l hf.compact] at hn
  let E := Real.exp (Limit.variance D Δ P.L z l f / 2)
  have hnum : Tendsto (fun q => (∫ φ, W q φ * Y φ ∂γ q)/Z q) atTop
      (𝓝 (E * (Volume.combined A g m z l X H (f ∘ euclid) v.val.val).re)) := by
    have h := (Complex.continuous_re.tendsto _).comp hn
    simp only [Complex.re_ofReal_mul] at h
    refine h.congr fun q => ?_
    simp only [Function.comp_apply,integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re]
    rfl
  have hden := d.ready.2.2.2.1 A g m d.positive F.critical z l f hf.compact X hx hen H hs
    (d.data.cut z l) (d.data.witness z l)
  have hden' : Tendsto (fun q => (∫ φ, W q φ ∂γ q)/Z q) atTop
      (𝓝 (Limit.transform A g m z l X f H)) :=
    hden.congr fun q => (cut_laplace P.odd.pos d.positive (d.data.witness z l q)
      (d.data.law z l q) hf.compact).2
  have hne := (zero_lt_one.trans_le (Limit.vol_jensen P.odd.pos d.positive (d.data.witness z l)
    hf.compact hden)).ne'
  have ht' := hnum.div hden' hne
  unfold X H at ht'
  rw [Limit.mobile_transform,mul_div_mul_left _ _ (show E ≠ 0 from (Real.exp_pos _).ne')] at ht'
  rw [response,Limit.reading_formula d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical hf.compact hen,
    sub_add_cancel]
  exact ht'.congr fun q => div_div_div_cancel_right₀ (h₀ q) _ _

end
end ConformalQFT.Radial.Mark
