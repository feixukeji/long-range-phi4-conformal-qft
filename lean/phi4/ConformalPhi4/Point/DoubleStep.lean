import ConformalPhi4.Point.FullRatio

/-! 确定性平移只在加倍的调节子下有大场界。零源步在该空间上线性，
也保持以 ε² 计价的大场项。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical Volume EndPoint FSp Initial
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B T a b c : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {n : ℕ}
  {F : Frame A g μ C B} {U : PairPlan P} {j : E3 → ℝ}

abbrev WideSpace (A : D.Dynamics P ε) :=
  ↥(anchoredSpace A.S.rg.σ A.S.rg.hσ P.L A.S.rg.h A.S.rg.t (2*P.κ) Δ₀)

lemma wide_rep (v : WideSpace A) :
    ∃ k : Family A, values k = v.val ∧ Volume.Input A (2*P.κ) {Δ₀} k := by
  have h := Anchored.spec v
  choose w hw using h.regular
  have he : values (A := A) w = v.val := funext hw
  refine ⟨w,he,?_⟩
  rw [Volume.Input,he]
  exact ⟨Wick.single_poly P.L rfl,
    ⟨h.support,fun Z hz => h.anchor Z (fun h => hz (singleton_subset_iff.mpr h)),h.regular⟩,
    h.field,h.star⟩

open Joint
attribute [local irreducible] Dg
lemma no_mass : mass 0 ≤ 0 := by simp [mass]

theorem wide_linear (G : F.Context U) (n : ℕ) (v v₁ v₂ : WideSpace A)
    (a b : ℝ) (e : v.val = a • v₁.val + b • v₂.val) :
    advance A g μ n 0 v.val =
      a • advance A g μ n 0 v₁.val + b • advance A g μ n 0 v₂.val := by
  obtain ⟨k,ek,hk⟩ := wide_rep v
  obtain ⟨p,ep,hp⟩ := wide_rep v₁
  obtain ⟨u,eu,hu⟩ := wide_rep v₂
  let R := G.ready.source
  have H := F.critical
  have hj := (Initial.located_zero {Δ₀}).1
  have hy := mem_singleton_self Δ₀
  obtain ⟨K,hK,⟨T⟩⟩ := R.line H hk hy n
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.orbit A
  obtain ⟨hs,hf,_⟩ := bulk_finite H R.small hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hκ : 0 ≤ 2*P.κ := by linarith [P.κp]
  have line (w : Family A) (hw : Volume.Input A (2*P.κ) {Δ₀} w) :=
    Q.stepLine (K := K) (w := w) (u := A.input g μ n) hκ A.alpha_nonneg P.odd
      hd A.S.pos A.radius_pos (H.couplings R.small n) hs hw.2.1.1 hf hw.2.2.1 (hw.off hy)
  obtain ⟨T₁⟩ := line p hp
  obtain ⟨T₂⟩ := line u hu
  have h (X) (φ) : k X φ = (a:ℂ)*p X φ + (b:ℂ)*u X φ := by
    change values k X φ = (a:ℂ)*values p X φ + (b:ℂ)*values u X φ
    rw [ek,ep,eu,e]; simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  unfold advance
  rw [← ek,← ep,← eu,R.full_response H T hK hk hy hj,R.full_response H T₁ hK hp hy hj,
    R.full_response H T₂ hK hu hy hj,← map_smul,← map_smul,← map_add]
  congr 1
  funext X φ
  simpa only [Pi.add_apply,Pi.smul_apply,Complex.real_smul] using!
    response_mark (L := P.L) (e := ε) Q hκ A.alpha_nonneg A.radius_pos T (H.couplings R.small n)
      Q' (factor_noise A.J.M hj no_mass) A.S.pos hs hf T₁ T₂ hp.2.1.1 hu.2.1.1 (hp.off hy)
      (hu.off hy) hp.2.2.1 hu.2.2.1 h X φ

def widePrice (U : PairPlan P) := stepPrice U 0 * max 1 (U.src.K₂*2)

lemma wide_pos (U : PairPlan P) : 0 < widePrice U :=
  mul_pos (step_pos ..) (zero_lt_one.trans_le (le_max_left ..))

lemma wide_charge (_G : F.Context U) (k : Family A) :
    U.charge A k ≤ ENNReal.ofReal (max 1 (U.src.K₂*2)) * mixed A 0 (2*P.κ) (values k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_right ..)) zero_le)
  rw [PairPlan.charge,ENNReal.ofReal_mul U.src.kp.le,ENNReal.ofReal_ofNat,mul_assoc,two_mul (mixed A 0 (2*P.κ) (values k))]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _)
    ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (A.S.ratio.trans F.small.2))
      zero_le).trans (le_max_right _ _))) zero_le

theorem wide_step (G : F.Context U) (n : ℕ) (v : WideSpace A) :
    ∃ w : WideSpace A, w.val = advance A g μ n 0 v.val ∧
      mixed A 0 (2*P.κ) w.val ≤ ENNReal.ofReal (widePrice U) * mixed A 0 (2*P.κ) v.val := by
  obtain ⟨k,ek,hk⟩ := wide_rep v
  have hj := Initial.located_zero {Δ₀}
  have hl := first_step F.critical G.ready hj no_mass n hk
  have ht := (G.star_step hk hj no_mass n).trans (mul_le_mul_of_nonneg_left (wide_charge G k) zero_le)
  rw [ek] at ht hl
  obtain ⟨hm,hf⟩ := hl
  rw [show Initial.nextRegion P.L {Δ₀} = {Δ₀} from center_next P] at hm
  let z := advance A g μ n 0 v.val
  have h₁ : Volume.large A 0 0 (2*P.κ) z ≤
      ENNReal.ofReal (stepPrice U 0) * Volume.large A 0 0 (2*P.κ) v.val :=
    (large_double (.inl rfl)).trans hf
  have h₂ : Volume.star A 0 0 z ≤
      ENNReal.ofReal (widePrice U) * mixed A 0 (2*P.κ) v.val := by
    rw [widePrice,ENNReal.ofReal_mul (step_pos ..).le,mul_assoc]; exact ht
  have hv := Anchored.spec v
  have h₃ : mixed A 0 (2*P.κ) v.val ≠ ⊤ := by
    exact (max_lt hv.star.lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.field).lt_top).ne
  refine ⟨⟨z,hm.1,fun Y h => hm.2.1 Y (fun e => h (e (mem_singleton_self _))),hm.2.2,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.field) h₁,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₃) h₂⟩,rfl,max_le h₂ ?_⟩
  refine (mul_le_mul_of_nonneg_left h₁ zero_le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
    (step_pos ..).le (le_max_left ..))) (le_max_right ..) zero_le zero_le

private lemma lift_linear {E : Type} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (T : W → W) (S : E → E) (he : ∀ x, (T x).val = S x.val)
    (hl : ∀ (v x y : W) (a b : ℝ), v.val = a • x.val + b • y.val →
      S v.val = a • S x.val + b • S y.val) :
    ∃ L : Module.End ℝ W, ∀ x, L x = T x := by
  refine ⟨⟨⟨T,?_⟩,?_⟩,fun _ => rfl⟩
  · intro x y
    apply Subtype.ext
    rw [Submodule.coe_add,he,he,he]
    simpa only [one_smul] using hl (x+y) x y 1 1 (by simp)
  intro a x
  apply Subtype.ext
  change (T (a • x)).val = (a • T x).val
  rw [Submodule.coe_smul_of_tower,he,he]
  simpa only [zero_smul,add_zero] using hl (a • x) x x a 0 (by simp)

theorem wide_operator (G : F.Context U) (n : ℕ) :
    ∃ L : Module.End ℝ (WideSpace A), ∀ v, (L v).val = advance A g μ n 0 v.val ∧
      mixed A 0 (2*P.κ) (L v).val ≤ ENNReal.ofReal (widePrice U) * mixed A 0 (2*P.κ) v.val := by
  choose T hT using wide_step G n
  obtain ⟨L,hL⟩ := lift_linear _ T (advance A g μ n 0) (fun v => (hT v).1) (wide_linear G n)
  exact ⟨L,fun v => by rw [hL]; exact hT v⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
