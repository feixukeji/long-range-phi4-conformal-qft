import ConformalPhi4.WardPhysicalDecay

/-! §7 单场插入。中心零源轨道对应任意平移点的真实场读数。
积分识别先在固定截断下完成，随后使用六次矩界去体积。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ} {γ : ℕ → Measure Sm}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}

lemma linear_eval (A : D.Dynamics P ε) (g m : ℝ) {z : E3} (hz : z ∈ cube Δ₀.pos) (φ : Sm) :
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ {Δ₀} φ
    wickData A g m 0 Δ₀ z .linear {Δ₀} ψ * Complex.exp (potentialAt A g m 0 {Δ₀} ψ) =
      ((φ:E3 → ℝ) z : ℂ) := by
  intro ψ
  have he : Wick.evaluate (Wick.anchor Δ₀) z ψ = (φ:E3 → ℝ) z := by
    rw [Wick.evaluate,trace_restrictSmooth _ _ _ hz,
      show (zeroIndex 2).val = 0 from rfl,pa_zero]
  rw [wickData,Wick.at_anchor,Wick.mark,potentialAt,mul_assoc,← Complex.exp_add,
    neg_add_cancel,Complex.exp_zero,mul_one,Wick.poly,he]
  rfl

variable (ready : ResponseReady D N A g m) (hg : 0 < g) (ctx : F.Context U)
  (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))

include ready hg ctx law in
theorem field_at_center {z : E3} (hz : z ∈ cube Δ₀.pos) {x : R3} (hf : HasCompactSupport f)
    (hr : Encloses (Initial.boxAt x r) f) (w : A.RealV)
    (hw : w.val.val = Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ z .linear) n) :
    MobileSource.reading A g m n l r x f w = onePoint γ (weightAt D (scalingDimension ε) g m P.L n l f) id z := by
  obtain ⟨room,rt,he,hs,hi,_⟩ := ready
  obtain ⟨v,hv,hp,hsp⟩ := F.wick_spare (y := Δ₀) rfl hz .linear 0
  have hk := rep_input (x := Δ₀) rfl v.val
  have hval : values (A.representative v.val) = wickData A g m 0 Δ₀ z .linear :=
    (rep_eq _).trans hv
  have hoff (X) (h : ¬ X ⊆ {Δ₀}) (φ) : values (A.representative v.val) X φ = 0 := by
    rw [hval,wickData,Wick.off (show X ≠ {Δ₀} from fun e => h (e.symm ▸ subset_rfl))]
  let V := fun φ : Sm => (φ:E3 → ℝ) z
  have heval (φ : Sm) : observable A g m {Δ₀} (values (A.representative v.val)) φ = (V φ:ℂ) := by
    rw [hval,observable,sum_eq_single_of_mem {Δ₀} (mem_powerset.mpr subset_rfl)]
    · exact linear_eval A g m hz φ
    intro Y _ hY
    simp only [wickData,Wick.off hY,zero_mul]
  have hint (q) : Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n l f q φ * V φ) (γ q) := by
    simpa only [powers,pow_one,pow_zero,mul_one,V] using
      powers_int P.odd.pos (dim_lower A) hg (law q) hf m 1 0 z z
  have h₁ := box_inserted_limit hs hi F.critical hg law hf
    (Initial.boxAt_poly P.odd.pos x r) hr hk hoff heval hint
  rw [hval] at h₁
  have hvac : Frame.finalValue A g m n l 0 w.val.val = 0 := by
    rw [hw,← hv]
    exact ctx.odd_subtraction rfl hsp hp _ _
  rw [mobile_quotient room rt he F.critical hf hr w hw,hvac,sub_zero]
  exact h₁.limUnder_eq.symm

include ready hg ctx law in
theorem field_at {R M : ℝ} (hf : Initial.BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (w : ℕ → A.RealV) (hw : ∀ i, (w i).val.val =
      Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ 0 .linear) i) (x : R3) :
    Frame.atPoint A g m r f hf.compact w n l x =
      onePoint γ (weightAt D (scalingDimension ε) g m P.L n l f) id (barePoint ((P.L:ℝ)^n) x) := by
  have ht := Initial.recenter_test hf x
  have ha := field_at_center ready hg ctx law Projection.origin_cube ht.bounded.compact
    (ht.encloses hr) (w n) (hw n)
  exact ha.trans (translate_one P.odd.pos law g m hf.compact x id measurable_id)

include hg law A in
lemma field_cut {q : ℕ} {v : Law} (h : D.IsCut (scalingDimension ε) g m P.L n l q v)
    (hf : HasCompactSupport f) {t : Test} (ht : HasCompactSupport t) :
    response v f t = ((P.L:ℝ)^n)^(scalingDimension ε) * ∫ x, t x *
      sample γ (weightAt D (scalingDimension ε) g m P.L n l f) (fun φ =>
        (φ : E3 → ℝ) (barePoint ((P.L:ℝ)^n) x)) q := by
  have := (law q).1
  obtain ⟨_,_,hC⟩ := gaussian_GF P.odd.pos (dim_lower A) (law q)
  have hp := pow_pos (zero_lt_one.trans P.L1) n
  have he := avg_single (weight_um P.odd.pos hg (law q) hC hf m) hC.um
    (bareSource_BC hp (scalingDimension ε) ht)
  rw [cut_response P.odd.pos hg h (law q) hf t]
  refine he.trans ?_
  rw [bare_integral hp,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [bare_source_point hp,← mul_assoc,← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hp]
  push_cast
  rw [show (3:ℝ)+((scalingDimension ε)-3) = (scalingDimension ε) by ring]
  exact mul_assoc _ _ _

include ready hg ctx law in
theorem field_integral {v : ℕ → Law} {z : Law}
    (hv : ∀ q, D.IsCut (scalingDimension ε) g m P.L n l q (v q))
    (hz : IsProbabilityMeasure z) (hl : WeakLim v atTop z)
    {R M : ℝ} (hf : Initial.BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (w : ℕ → A.RealV) (hw : ∀ i, (w i).val.val =
      Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ 0 .linear) i)
    {t : Test} (ht : HasCompactSupport t) :
    response z f t = ((P.L:ℝ)^n)^(scalingDimension ε) * ∫ x, t x * Frame.atPoint A g m r f hf.compact w n l x := by
  have hp (q) := (law q).1
  have hp' (q) : IsProbabilityMeasure (v q) := by
    obtain ⟨_,_,_,_,_,_,hu,_⟩ := hv q; exact hu
  have hx : Measurable (barePoint ((P.L:ℝ)^n)) :=
    ((continuous_const_smul _).comp euclid.symm.continuous).measurable
  have hs := ready.2.2.2.1
  have h₆ : SixAt A g m := ready.2.2.2.2.2
  have h₁ : PairLimit γ (weightAt D (scalingDimension ε) g m P.L n l f) (fun x _ => x) := by
    simpa only [pow_one,pow_zero,mul_one] using h₆ n l γ law f hf.compact 1 0 (by decide)
  have hm := weightAt_meas D (scalingDimension ε) g m P.odd.pos n l hf.compact
  have hu := (h₁.spread hm continuous_fst hx hx (show Integrable t from t.integrable)).const_mul (((P.L:ℝ)^n)^(scalingDimension ε))
  have h₂ := ((cut_moments hs F.critical hg hv).mixed hl hf.compact ht).2.2
  simp_rw [field_at ready hg ctx law hf hr w hw]
  exact tendsto_nhds_unique (h₂.congr fun q => field_cut (A := A) hg law (hv q) hf.compact ht) hu

end
end ConformalPhi4.Limit
