import ConformalPhi4.UV.Translate
import ConformalPhi4.UV.MovingRegion
import ConformalPhi4.UV.Quadratic

/-! 由同一体流的定理 F 识别不同中心的特征泛函。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open Smear CutMeas CD BMS
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {ρ : Mollifier R3} {Δ a g m : ℝ} {ha : 0 < a} {π : Law}

theorem IR.tr_char (hπ : IR Δ ρ g m ha π)
    (hdata : HasTheoremFData Δ ρ ha (a ^ (-(3-4*Δ)) * g) (a ^ (-(3-2*Δ)) * m))
    (z : R3) {f : 𝓢(R3,ℝ)} (hf : HasCompactSupport f) :
    char π (tr z f) = char π f := by
  obtain ⟨s,v,η,mw,ℓ,rfl,h,S,M,hN,⟨I⟩,hm,hℓ,hn,Ba⟩ := hdata
  have ht := mul_pos ha hℓ
  obtain ⟨R,T⟩ := fU_tst s.D.Δ ht hf
  obtain ⟨x,C,hx⟩ := I.insP T 0
  obtain ⟨y,D,hy⟩ := I.insP T (-(Real.pi/2))
  rw [hπ.char_eq h S M hN I hm hℓ hn Ba f T hx hy]
  obtain ⟨δ,DD,Mx,H⟩ := prof_of irCutoff
  have hd := half_pos H.δ0
  have hz := shifted_profile H (v := 0) (by simpa using hd.le)
  obtain ⟨cM,cu,β₀,c₁,hcu,hβ₀,hc₁,hreg⟩ := moving_region hz v
  have ht₀ : Tendsto (fun n : ℕ => ((n:ℝ)+β₀) * (a*ℓ)) atTop atTop :=
    (tendsto_atTop_add_const_right _ β₀ tendsto_natCast_atTop_atTop).atTop_mul_const ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht₀.eventually_ge_atTop (‖z‖/(δ/2)))
  let b := fun n : ℕ => (((n+k:ℕ):ℝ)+β₀) * (a*ℓ)
  have hb (n) : 0 < b n := mul_pos (by positivity) ht
  have hbt : Tendsto b atTop atTop := ht₀.comp (tendsto_add_atTop_nat k)
  have hβ (n) : β₀ ≤ b n / (a*ℓ) := by
    unfold b; rw [mul_div_cancel_right₀ _ ht.ne']
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hχ (n) := shifted_profile H (v := (b n)⁻¹ • z) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hb n)),inv_mul_le_iff₀ (hb n)]
    exact (div_le_iff₀ hd).mp (hk (n+k) (by omega)))
  choose G w hB hJ hr hD hv using fun n => hreg _ (hβ n) _ (hχ n)
  have ht' : Tendsto (fun n => ((G n).ρ₀:ℝ)) atTop atTop :=
    tendsto_atTop_mono hr ((hbt.atTop_div_const ht).const_mul_atTop hc₁)
  have h₁ := insert_limit h S M hN I T (z := x) (c := 0) (C := C) hx hcu G w hB hJ ht'
  have h₂ := insert_limit h S M hN I T (z := y) (c := -(Real.pi/2)) (C := D) hy hcu G w hB hJ ht'
  obtain ⟨⟨ν,hν⟩,hl⟩ := hπ.2 irCutoff b hb hbt
  refine tendsto_nhds_unique (weak_char (fun n => (hν n).prob) hπ.1 (hl ν hν) (tr z f)) ?_
  have hc : Continuous (Function.uncurry read) := by unfold Function.uncurry read; fun_prop
  refine ((hc.tendsto (x,y)).comp (h₁.prodMk_nhds h₂)).congr' ?_
  filter_upwards [ht'.eventually_ge_atTop (R:ℝ)] with n hnR
  obtain ⟨μ,Tm',hμ,_,hTm,_,he⟩ := hν n
  have he' : Tm' = Tm ρ ha := funext fun φ => ContinuousLinearMap.ext fun f =>
    (hTm φ f).trans (Tm_apply ρ ha φ f).symm
  have hM : ((G n).ρ₀ : ℝ) ≤ (G n).M := by exact_mod_cast (G n).hM
  simp only [Function.comp_apply,Function.uncurry_apply_pair]
  rw [he,he']
  exact (read_identity T _).symm.trans
    (shifted_cut_char hm hℓ h.rad hn Ba (hχ n) (hb n) hμ (hB n).hR (hD n)
      (hv n) T (hnR.trans hM)).symm

theorem IR.stationary (hπ : IR Δ ρ g m ha π)
    (hdata : HasTheoremFData Δ ρ ha (a ^ (-(3-4*Δ)) * g) (a ^ (-(3-2*Δ)) * m))
    (z : R3) : π.map (move z) = π := by
  have := hπ.1
  have hp := Measure.isProbabilityMeasure_map (μ := π) (move_meas z).aemeasurable
  apply Determined.ext_charFun_cs
  intro f hf
  rw [integral_map (move_meas _).aemeasurable (WeakConv.cexp_cont f).aestronglyMeasurable]
  exact hπ.tr_char hdata z hf

theorem IR.localMoment (hπ : IR Δ ρ g m ha π)
    (hdata : HasTheoremFData Δ ρ ha (a ^ (-(3-4*Δ)) * g) (a ^ (-(3-2*Δ)) * m))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, Quadratic π (Limit.dLocal i ((512:ℝ)^i)⁻¹) B) :
    LocalMoment π (1+B) := by
  have := hπ.1
  apply local_of_quadratic hb
  intro i x
  filter_upwards [h i] with t ht
  have hc : HasCompactSupport (t • Limit.dLocal i ((512:ℝ)^i)⁻¹ : 𝓢(R3,ℝ)) :=
    HasCompactSupport.smul_left (f := fun _ => t) (Limit.dLocal_cs _ _)
  have eq : t • probe i x =
      tr (DCutoff.euclid x) (t • Limit.dLocal i ((512:ℝ)^i)⁻¹) := by ext; rfl
  rw [eq,hπ.tr_char hdata _ hc]
  exact ht

end
end ConformalPhi4.Flow.FC.UV
