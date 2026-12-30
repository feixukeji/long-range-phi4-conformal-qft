import ConformalPhi4.WardBareComparison
import ConformalPhi4.Limit.Translation
import ConformalPhi4.WardSlopeRuns

/-! Moving source, common lower bound and the spectral trajectory for the potential derivative. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) mobileEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp
include room rt he hc in
theorem mobile_laws : Frame.MobileLaws A g m := by
  constructor
  · intro n l j X Y hX hY hx hy
    have h₁ := eval_one room rt he hc n l (unit_before room.toRoom hc n hX).fits hx
    have h₂ := eval_one room rt he hc n l (unit_before room.toRoom hc n hY).fits hy
    have h := Evaluates.eq rt hc h₁ h₂ (Eventually.of_forall fun a _ φ _ =>
      (density_unit A g m n X j φ).trans (density_unit A g m n Y j φ).symm)
    simp only [Frame.mobileZ,price_eq]
    exact congrArg Complex.re h
  · intro n l j X Y hX hY hx hy v
    obtain ⟨w,hw⟩ := anchored_before room he hc rfl v.val
    have h₁ := eval_pair room rt he hc n l (unit_before room.toRoom hc n hX).fits hw.fits hx
    have h₂ := eval_one room rt he hc n l (join_before room.toRoom hc n hX hw).fits hx
    have h₃ := eval_pair room rt he hc n l (unit_before room.toRoom hc n hY).fits hw.fits hy
    have h₄ := eval_one room rt he hc n l (join_before room.toRoom hc n hY hw).fits hy
    have h := Evaluates.eq rt hc (h₁.add h₂) (h₃.add h₄) (Eventually.of_forall fun a _ φ _ =>
      (density_collect A g m n X j w φ).symm.trans (density_collect A g m n Y j w φ))
    have h' := congrArg Complex.re h
    simp only [Complex.add_re] at h'
    simp only [Frame.mobileSingle,Frame.mobilePair,price_eq,pair_eq_series]
    exact h'
  · intro n l j X hX hj
    have hu := (unit_before room.toRoom hc n hX).fits
    have hv := hu.one room he hc n (located_zero _)
    have h₁ := eval_one room rt he hc (n+1) l hv hj
    have h₂ := eval_one room rt he hc (n+1) l
      (unit_before room.toRoom hc (n+1) (next_poly (P := P) P.odd hX)).fits hj
    obtain ⟨_,ht⟩ := hu.next_bound
    have hh := Evaluates.eq rt hc h₁ h₂ (by
      filter_upwards [ht,eventually_ge_atTop 29] with a ha ha' _ φ hp
      exact same_density room he hc ha' n _ hX ha.1.controlled ha.2 j φ hp)
    simp only [Frame.mobileZ,price_eq]
    exact congrArg Complex.re hh
  · intro n l j X hX hj v
    obtain ⟨w,hw⟩ := anchored_before room he hc rfl v.val
    have h := evaluate_swap room rt he hc n l hX hw hj
    dsimp only at h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re] at hh
    simp only [Frame.mobilePair,Frame.mobileSingle,pair_eq_series,price_eq]
    exact hh

omit [NeZero P.L] in
theorem mobile_laws_eventually (h₁ : Boosted P 27) (h₂ : Boosted P 81) (D : DCutoff) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → Frame.MobileLaws A g m := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  filter_upwards [markRoom_eventually h₁ h₂ D,terminal_eventually h₁ D,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with ε hr ht he
  intro A g m hc
  have hs : P.A*ε ≤ P.cL := by rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  exact mobile_laws (hr A) (ht A) hs hc

end
end ConformalPhi4.Volume

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}

lemma mobile_transform (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (x : R3) (f : Test) :
    transform A g m n l (Initial.boxAt x r) f (Initial.offset A n f) =
      Real.exp (variance D (scalingDimension ε) P.L n l f / 2) *
        Frame.MobileSource.den A g m n l r x f := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  rw [Frame.MobileSource.den,price_eq]
  rfl

lemma variance_recenter (D : DCutoff) (Δ : ℝ) (L n l : ℕ) (f : Test)
    (hf : HasCompactSupport f) (x : R3) :
    variance D Δ L n l (Initial.recenter f hf x) = variance D Δ L n l f := by
  unfold variance
  conv_rhs => rw [← integral_add_right_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Initial.recenter_apply]
  congr 1
  conv_rhs => rw [← integral_add_right_eq_self _ x]
  simp only [Initial.recenter_apply,add_sub_add_right_eq_sub]

theorem mobile_floor (hs : SingleFormula D P ε) (hc : A.Critical g m) (hg : 0 < g) :
    Frame.MobileFloor A g m := by
  intro R M r f hf hr n l x
  let u := Initial.recenter f hf.compact x
  have h := Initial.recenter_test hf x
  have he : Encloses (Initial.boxAt (-x) r) u := h.encloses hr
  have hu : HasCompactSupport u := h.bounded.compact
  have ht : BoundedTest R M f := hf
  choose ν hν using fun q => D.exists_cut (scalingDimension ε) P.odd.pos hg m n l q
  have h₀ := hs A g m hg hc n l u hu _ (Initial.boxAt_poly P.odd.pos (-x) r) he
    (Initial.offset A n u) (Initial.H_shift D (Initial.dim_lower A) P.L1.le n u) ν hν
  have h₁ := vol_jensen P.odd.pos hg hν hu h₀
  rw [mobile_transform,show variance D (scalingDimension ε) P.L n l u = _ from
    variance_recenter D _ P.L n l f hf.compact x] at h₁
  have hv := variance_bound D (dim_lower A) P.L1 (dim_upper A) ht.compact ht.mass ht.sup n l
  refine h₁.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    ((le_abs_self _).trans hv) (by norm_num : (0:ℝ) ≤ 2))) (abs_nonneg _)

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open FluctuationLaw
lemma tilt_shift {Λ : ℝ} (hΛ : 0 < Λ) (Δ : ℝ) (hf : HasCompactSupport f) (x : R3) (φ : Sm) :
    smearSource (bareSource Λ Δ (Initial.recenter f hf x)) (translate (Λ • x.ofLp) φ) =
      smearSource (bareSource Λ Δ f) φ := by
  unfold smearSource
  conv_rhs => rw [← integral_add_right_eq_self _ (Λ • x.ofLp)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [bareSource,Volume.nextSource,Function.comp_apply,translate_apply,Initial.recenter_apply,
    smul_add,inv_smul_smul₀ hΛ.ne',map_add euclid]
  rfl

theorem translate_sample {Δ : ℝ} {L n m q : ℕ} {γ : Measure Sm}
    (hL : 1 ≤ L) (law : D.Gaussian Δ L (n+m) q γ)
    (g μ : ℝ) (hf : HasCompactSupport f) (x : R3)
    (F : Sm → ℝ) (hF : Measurable F) :
    avg γ (weightAt D Δ g μ L n m (Initial.recenter f hf x) q) F =
      avg γ (weightAt D Δ g μ L n m f q) (F ∘ translate ((L:ℝ)^n • x.ofLp)) := by
  let Λ := (L:ℝ)^n
  let t := Λ • x.ofLp
  let W := weightAt D Δ g μ L n m (Initial.recenter f hf x) q
  let V := weightAt D Δ g μ L n m f q
  have hΛ : 0 < Λ := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  have hh : HasCompactSupport (Initial.recenter f hf x) :=
    hf.comp_homeomorph (Homeomorph.addRight x)
  have hW : Measurable W := weightAt_meas D Δ g μ hL n m hh q
  have he : ∀ᵐ φ ∂γ, W (translate t φ) = V φ := by
    filter_upwards [law.2.2.2.2] with φ hφ
    unfold W V weightAt gibbs t
    rw [V_translate D _ _ _ (side_positive hL (n+m) q) hφ,tilt_shift hΛ]
  have hprod : Measurable (fun φ => W φ * F φ) := hW.mul hF
  unfold avg
  conv_lhs => rw [← gaussian_translate law t,integral_map (translate_meas t).aemeasurable
    hprod.aestronglyMeasurable,integral_map (translate_meas t).aemeasurable hW.aestronglyMeasurable]
  exact congrArg₂ (· / ·) (integral_congr_ae (he.mono fun φ h => congrArg (· * F (translate t φ)) h))
    (integral_congr_ae he)

theorem translate_one {Δ : ℝ} {L n m : ℕ} {γ : ℕ → Measure Sm}
    (hL : 1 ≤ L) (law : ∀ q, D.Gaussian Δ L (n+m) q (γ q))
    (g μ : ℝ) (hf : HasCompactSupport f) (x : R3)
    (F : ℝ → ℝ) (hF : Measurable F) :
    onePoint γ (weightAt D Δ g μ L n m (Initial.recenter f hf x)) F 0 =
      onePoint γ (weightAt D Δ g μ L n m f) F ((L:ℝ)^n • x.ofLp) := by
  apply congrArg (limUnder atTop)
  funext q
  have h := translate_sample hL (law q) g μ hf x (fun φ => F ((φ:E3 → ℝ) 0))
    (hF.comp (ev_meas_at _))
  simp only [Function.comp_def,translate_apply,zero_add] at h
  exact h

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {ε g μ Δ : ℝ} {A : D.Dynamics P ε} {f : Test} {L n m q : ℕ}
  {γ : ℕ → Measure Sm} {X : Finset Blk}

theorem box_inserted_limit (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε)
    (hc : A.Critical g μ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q))
    (hf : HasCompactSupport f) {B : Finset Blk} (hb : IsPoly P.L 0 B) (hr : Encloses B f)
    {x : Blk} {k : Family A} (hk : Volume.Input A P.κ {x} k)
    (hX : ∀ Y, ¬Y ⊆ X → ∀ φ, values k Y φ = 0)
    {F : Sm → ℝ} (he : ∀ φ, observable A g μ X (values k) φ = (F φ : ℂ))
    (hF : ∀ q, Integrable (fun φ => weightAt D (BMS.scalingDimension ε) g μ P.L n m f q φ *
      F φ) (γ q)) :
    Tendsto (sample γ (weightAt D (BMS.scalingDimension ε) g μ P.L n m f) F) atTop
      (𝓝 ((inserted A g μ n m B f (Dynamics.Initial.offset A n f) (values k)).re /
        transform A g μ n m B f (Dynamics.Initial.offset A n f))) := by
  let Δ := BMS.scalingDimension ε
  let W := weightAt D Δ g μ P.L n m f
  let Z := fun q => ∫ φ, Real.exp (-D.V Δ g μ (side P.L (n+m) q) φ) ∂γ q
  let M := fun q => ∫ φ, W q φ * F φ ∂γ q
  have h0 (q) : Z q ≠ 0 := by
    have := (law q).1
    exact (integral_exp_pos (D.integrable_density hg Δ μ _)).ne'
  have eq (q : ℕ) (φ : Sm) : observable A g μ X (values k) φ * (W q φ : ℂ) =
      ((W q φ * F φ : ℝ) : ℂ) := by rw [he,Complex.ofReal_mul,mul_comm]
  have hi' : ∀ᶠ q in atTop, Integrable
      (fun φ => observable A g μ X (values k) φ * (W q φ : ℂ)) (γ q) := by
    simp only [eq]; exact Eventually.of_forall fun q => (hF q).ofReal
  have hnum := hi A g μ hg hc n m f hf _ hb hr (Dynamics.Initial.offset A n f) (Dynamics.Initial.H_shift D (Dynamics.Initial.dim_lower A) P.L1.le n f)
    x X k hk hX γ law hi'
  change Tendsto (fun q => (∫ φ, observable A g μ X (values k) φ * (W q φ : ℂ) ∂γ q) /
    (Z q : ℂ)) _ _ at hnum
  have ht : Tendsto (fun q => M q / Z q) atTop
      (𝓝 (inserted A g μ n m B f (Dynamics.Initial.offset A n f) (values k)).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hnum).congr fun q => ?_
    simp only [Function.comp_apply,eq,integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re,M]
  choose u hu using fun q => D.exists_cut Δ P.odd.pos hg μ n m q
  have hd := hs A g μ hg hc n m f hf B hb hr (Dynamics.Initial.offset A n f)
    (Dynamics.Initial.H_shift D (Dynamics.Initial.dim_lower A) P.L1.le n f) u hu
  have hz := vol_jensen P.odd.pos hg hu hf hd
  have hden : Tendsto (fun q => (∫ φ, W q φ ∂γ q)/Z q) atTop (𝓝 (transform A g μ n m B f (Dynamics.Initial.offset A n f))) :=
    hd.congr fun q => (cut_laplace P.odd.pos hg (hu q) (law q) hf).2
  refine (ht.div hden (zero_lt_one.trans_le hz).ne').congr fun q => ?_
  rw [Pi.div_apply,div_div_div_cancel_right₀ (h0 q)]; rfl

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
  (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε) (hg : 0 < g)
  {γ : ℕ → Measure Sm} (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))

include room rt he hc in
lemma mobile_quotient {x : R3} (hf : HasCompactSupport f) (hr : Encloses (Initial.boxAt x r) f)
    (v : A.RealV) {k : Data A} (hv : v.val.val = Initial.propagate A g m 0 0 k n) (l : ℕ) :
    MobileSource.reading A g m n l r x f v =
    (inserted A g m n l (Initial.boxAt x r) f (Initial.offset A n f) k).re /
      transform A g m n l (Initial.boxAt x r) f (Initial.offset A n f) -
        Frame.finalValue A g m n l 0 v.val.val := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have hb := Initial.boxAt_poly P.odd.pos x r
  obtain ⟨w,hw⟩ := anchored_before room he hc rfl v.val
  have h : Confined (Initial.boxAt x r) (Initial.offset A n f) :=
    fun _ hx => hr _ (Initial.H_support D (Initial.dim_lower A) P.L1.le n f hx)
  have hr' : Initial.Encloses (Initial.boxAt x r) f := hr
  have h₀ := drop_shift_series room rt he hc n l hb h (hr'.located hf) hw
  rw [bare_series,Complex.re_ofReal_mul,mobile_transform,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [propagated_eq] at hv
  simp only [MobileSource.reading,mobilePair,pair_eq_series,price_eq,Volume.combined,unitData,
    Complex.add_re,← hv,h₀]
  rfl

variable {C B : ℝ} {U : PairPlan P} {F : Dynamics.Frame A g m C B}
  (ctx : F.Context U)

include room rt he hc hs hi hg law ctx in
theorem slope_at_zero {x : R3} (hf : HasCompactSupport f) (hr : Encloses (Initial.boxAt x r) f)
    (w : A.RealV) (hw : w.val.val = Initial.propagate A g m 0 0 (derivativeData A g m Δ₀ 0) n) :
    MobileSource.reading A g m n l r x f w =
      onePoint γ (weightAt D (scalingDimension ε) g m P.L n l f)
        (Ward1.v1 g m (D.P (scalingDimension ε) 0 1 0)) 0 := by
  let z := (0:E3)
  let y := Δ₀
  let c := variance₀ A
  let V := fun φ : Sm => Ward1.v1 g m c ((φ:E3 → ℝ) z)
  have hz : z ∈ cube y.pos := Projection.origin_cube
  obtain ⟨v,hv,hp,hsp⟩ := F.derivative_input (y := y) rfl hz
  have hk := rep_input (x := y) rfl v.val
  have hval : values (A.representative v.val) = derivativeData A g m y z := (rep_eq _).trans hv
  have hoff (X) (h : ¬ X ⊆ {y}) (φ) : values (A.representative v.val) X φ = 0 := by
    have hX : X ≠ {y} := fun e => h (e.symm ▸ subset_rfl)
    rw [hval,derivativeData,pin_off _ hX]
  have heval (φ : Sm) : observable A g m {y} (values (A.representative v.val)) φ = (V φ:ℂ) := by
    rw [hval,observable,sum_eq_single_of_mem {y} (mem_powerset.mpr subset_rfl)]
    · exact Frame.derivative_eval A g m y hz φ
    intro Y _ hY
    simp only [derivativeData,pin_off _ hY,zero_mul]
  have hint (q) : Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n l f q φ *
      V φ) (γ q) := by
    have h (i : ℕ) := powers_int P.odd.pos (dim_lower A) hg (law q) hf m i 0 z z
    refine (((h 3).const_mul (4*g)).add ((h 1).const_mul (2*m-12*g*c))).congr ?_
    filter_upwards with φ
    simp only [powers,Pi.add_apply,V,Ward1.v1]; ring
  have h₁ := box_inserted_limit hs hi hc hg law hf (Initial.boxAt_poly P.odd.pos x r) hr hk hoff heval hint
  rw [hval] at h₁
  have hvac : Frame.finalValue A g m n l 0 w.val.val = 0 := by
    rw [hw,← hv]
    exact ctx.odd_subtraction rfl hsp hp _ _
  rw [mobile_quotient room rt he hc hf hr w hw,hvac,sub_zero,← bare_variance A]
  exact h₁.limUnder_eq.symm

include room rt he hc hs hi hg law ctx in
theorem slope_at {R M : ℝ} (hf : Initial.BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (w : ℕ → A.RealV) (hw : ∀ i, (w i).val.val =
      Initial.propagate A g m 0 0 (derivativeData A g m Δ₀ 0) i) (x : R3) :
    Frame.atPoint A g m r f hf.compact w n l x =
      (actual D (scalingDimension ε) g m P.L n l γ f).V (barePoint ((P.L:ℝ)^n) x) := by
  have ht := Initial.recenter_test hf x
  have ha := slope_at_zero room rt he hc hs hi hg law ctx ht.bounded.compact
    (ht.encloses hr) (w n) (hw n)
  have hm : Measurable (Ward1.v1 g m (D.P (scalingDimension ε) 0 1 0)) := by
    unfold Ward1.v1; fun_prop
  exact ha.trans (translate_one P.odd.pos law g m hf.compact x _ hm)

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame Dichotomy
variable {C B : ℝ} {U : PairPlan P} {F : Dynamics.Frame A g m C B}
local notation "O" => A.Center (-1)
local notation "Y₁" => O × (ℝ × O)

theorem spectral_slope_runs (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
    (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε) (hg : 0 < g)
    (ctx : F.Context U) (laws : MobileLaws A g m) (reg : RegionSmall P B ε) :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ S : ℕ → Module.End ℝ (ℝ × Y₁), ∃ t > (0:ℝ),
    ∃ p : Abstract.Lagged (fun i => F.odd (0+i)) S t, ∃ z : ℝ × O,
    Abstract.OddColumns S (Wick.rate P.L ε .linear) (oddLoss P B ε)
        (columnPrice P C B .linear * ε) ∧
    ∀ (γ : ℕ → ℕ → ℕ → Measure Sm),
    (∀ n l q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ n l q)) →
    ∀ f : Test, HasCompactSupport f →
      Abstract.Runs P.L (scalingDimension ε) true (fun i => ‖it S i (p.start z)‖)
        (fun n l x => (actual D (scalingDimension ε) g m P.L n l (γ n l) f).V
          (barePoint ((P.L:ℝ)^n) x)) := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨S,t,ht,p,z,hS,w,hw,_,hh⟩ := ctx.slope_runs laws reg (mobile_floor hs F.critical hg)
  refine ⟨S,t,ht,p,z,hS,fun γ law f hf => ?_⟩
  obtain ⟨R,M,hf'⟩ := Initial.boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  have h := hh f hf' r hr.le
  have heq := funext fun n => funext fun l => funext fun x =>
    slope_at room rt he F.critical hs hi hg (law n l) ctx hf' hr.le w hw x
  rwa [heq] at h

end
end ConformalPhi4.Limit
