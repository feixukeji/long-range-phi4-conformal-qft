import ConformalPhi4.UV.Bulk.Vacuum

/-! 局部抽取的全部六个系数。在原点附近固定支集后，
混合项用坐标场的极化，再由平移不变性统一到所有根。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {j : ℕ}
local notation "V" => Space X

def line (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (v : V) (j : ℕ) :=
  iteratedDeriv j (fun t : ℝ => average O J k X (t • v)) 0

lemma line_eq (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ)
    (hx : IsPoly P.L 0 X) (v : V) (hi : j ≤ 9) :
    line O J k v j = iteratedFDeriv ℝ j (average O J k X) 0 (fun _ => v) := by
  simpa only [zero_add,line] using iteratedDeriv_affine
    (show ContDiff ℝ 9 (average O J k X) from (dominated O J k hx).contDiff) 0 v hi

def scaleCost (h t : ℝ) (j : ℕ) := t^j * (h^j / (j.factorial:ℝ))⁻¹

lemma line_bound {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (v : V)
    {f : Space X → ℂ} (hf : fieldJet h f 0 ≤ ENNReal.ofReal b) (hi : j ≤ 9) :
    ‖iteratedFDeriv ℝ j f 0 (fun _ => v)‖ ≤
      scaleCost h (directionNorm 6 (by decide) X v + 1) j * b := by
  let t := directionNorm 6 (by decide) X v + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (apply_nonneg _ _) one_pos
  have he := (Projection.sharp_scale (directionNorm 6 (by decide) X)
    (iteratedFDeriv ℝ j f 0) (r := fun _ => t) (fun _ => ht) (fun _ => v)
      (fun _ => le_add_of_nonneg_right zero_le_one)).trans
    (mul_le_mul_of_nonneg_left (sharp_le_of_fieldJet hh hf hi) zero_le)
  rw [prod_const,card_univ,Fintype.card_fin,← ENNReal.ofReal_mul (by positivity),← mul_assoc] at he
  exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ t^j * (h^j / (j.factorial:ℝ))⁻¹ * b by positivity)).mp he

lemma mean_at_zero (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (hx : IsPoly P.L 0 X) :
    fieldJet O.S.rg.h (average O J k X) 0 ≤ ENNReal.ofReal (2^X.card * remCost O) := by
  obtain ⟨F,hF⟩ := (O.adm k).regular X hx
  have hr := rem_bound O k hx
  rw [← hF] at hr
  have ht := ((Bulk.estimate O J).mean_jet P.κp.le
    (mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    O.hpos hx.2 F (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr)).2 0
  have hz : largeReg (2*P.κ) (0 : V) = 1 := by simp [largeReg,gradientEnergy]
  simp only [hz,ENNReal.ofReal_one,mul_one] at ht
  unfold average translated
  rw [← hF,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  exact ht.trans (mul_le_mul_of_nonneg_left hr zero_le)

lemma line_close (ht : O.Ten) (h : Higher O) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hx : IsPoly P.L 0 X) (v : V) (hi : j ≤ 9) :
    Close (fun k => line O (O.J k) k v j) (fun k => line O J k v j) := by
  let c := scaleCost O.S.rg.h (directionNorm 6 (by decide) X v + 1) j
  have hc : 0 < c := by
    have hh := O.hpos
    have hq := apply_nonneg (directionNorm 6 (show 2 ≤ 6 from O.S.rg.hσ) X) v
    unfold c scaleCost; positivity
  have hu (I : O.S.rg.Shell) (k) : ‖line O I k v j‖ ≤ c * (2^X.card * remCost O) := by
    rw [line_eq O I k hx v hi]
    exact line_bound O.hpos (mul_nonneg (by positivity) (remCost_nn O)) v (mean_at_zero O I k hx) hi
  refine Close.of_bound (fun k => ⟨hu _ k,hu _ k⟩) ?_
  rw [Metric.tendsto_nhds]
  intro δ hd
  have hd' := div_pos (half_pos hd) hc
  filter_upwards [average_limit ht h hj hg X.card hd'] with k hk
  have he := fieldJet_le_fieldNorm_mul O.S.rg.h (2*P.κ) (difference O J k X) 0
  rw [show largeReg (2*P.κ) (0:V) = 1 by simp [largeReg,gradientEnergy],ENNReal.ofReal_one,mul_one] at he
  have hm := line_bound O.hpos hd'.le v (he.trans (hk X hx le_rfl)) hi
  have ha (I) : ContDiff ℝ 9 (average O I k X) := (dominated O I k hx).contDiff
  rw [difference,iteratedFDeriv_sub_apply ((ha _).of_le (by exact_mod_cast hi)).contDiffAt
    ((ha _).of_le (by exact_mod_cast hi)).contDiffAt,sub_apply] at hm
  rw [dist_zero_right,line_eq O _ k hx v hi,line_eq O J k hx v hi]
  exact hm.trans_lt (by rw [show scaleCost _ _ _ = c from rfl,mul_div_cancel₀ _ hc.ne']; exact half_lt_self hd)

def polarized (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (X : Finset Blk) (ν : Fin 3) : ℂ :=
  let v := cut X (crdF ν (bar X ν))
  (line O I k (test X + v) 2 - line O I k (test X) 2 - line O I k v 2)/2

theorem coef_all (ht : O.Ten) (h : Higher O) (h₂ : Second O) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hx : IsPoly P.L 0 X) (i : Fin 6) :
    Close (fun k => coef O (O.J k) k X i) (fun k => coef O J k X i) := by
  have hm (ν : Fin 3) : Close (fun k => polarized O (O.J k) k X ν) (fun k => polarized O J k X ν) := by
    let v := cut X (crdF ν (bar X ν))
    have hp (w : V) := line_close ht h hj hg hx w (j := 2) (by decide)
    exact ((hp (test X + v)).pair ((hp (test X)).pair (hp v))).map
      (f := fun z => (z.1-z.2.1-z.2.2)/2) (by fun_prop)
  have aux (ν : Fin 3) := (((g_close O).pair ((m_close O).pair (ct_close hj hg))).pair (hm ν)).map
    (f := fun z => Complex.exp ((X.card:ℂ) *
      (3*z.1.1*(z.1.2.2:ℂ)^2 - z.1.2.1*(z.1.2.2:ℂ))) / X.card * z.2) (by fun_prop)
  have hv := (((g_close O).pair ((m_close O).pair (ct_close hj hg))).pair
    (jet_close h₂ hj hg hx (j := 0) (by decide))).map
    (f := fun z => Complex.exp ((X.card:ℂ) *
      (3*z.1.1*(z.1.2.2:ℂ)^2 - z.1.2.1*(z.1.2.2:ℂ))) / X.card * z.2) (by fun_prop)
  have he : -(2 * scalingDimension ε) = -(3-ε)/2 := by unfold scalingDimension; ring
  simp only [ctAt,Orbit.ct,he] at aux hv
  fin_cases i
  · exact coef_close h₂ hj hg hx (.inl rfl)
  · exact coef_close h₂ hj hg hx (.inr rfl)
  · exact aux 0
  · exact aux 1
  · exact aux 2
  · exact hv

def CoefPairs (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (d b : ℝ) :=
  ∀ X, IsPoly P.L 0 X → X.card ≤ 8 → ∀ i,
    ‖coef O (O.J k) k X i‖ ≤ b ∧ ‖coef O J k X i‖ ≤ b ∧
      ‖coef O (O.J k) k X i - coef O J k X i‖ ≤ d

lemma root (O : Orbit P ε) (hx : IsPoly P.L 0 X) (hn : X.card ≤ 8) :
    ∃ Y ∈ Flow.sm P.L FSp.Δ₀, ∀ I : O.S.rg.Shell, ∀ k i, coef O I k X i = coef O I k Y i := by
  obtain ⟨x,hm⟩ := hx.1.1
  have he : translateBlock x.pos FSp.Δ₀ = x := by
    ext j <;> simp [translateBlock,FSp.Δ₀,hx.2 x hm]
  have hs := (sm_translate P.odd.pos x.pos FSp.Δ₀).trans (congrArg (Flow.sm P.L) he)
  have hu : X ∈ Flow.sm P.L x := (mem_sm_iff P.odd.pos).mpr ⟨by rw [hx.2 x hm]; exact hx,hn,hm⟩
  rw [← hs] at hu
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hu
  exact ⟨Y,hY,fun I k i => stepRCoef_shift I.M _ (O.adm k).symmetry x.pos
    ((mem_sm_iff P.odd.pos).mp hY).1 ((O.adm k).regular _ hx) i⟩

lemma finite_close {ι : Type} [Fintype ι] (f g : ι → ℕ → ℂ)
    (h : ∀ i, Close (f i) (g i)) :
    ∃ b ≥ (0:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, ∀ i, ‖f i k‖ ≤ b ∧
      ‖g i k‖ ≤ b ∧ ‖f i k - g i k‖ ≤ d := by
  have aux (i) : ∃ b ≥ (0:ℝ), ∀ k, ‖f i k‖ ≤ b ∧ ‖g i k‖ ≤ b := by
    obtain ⟨K,hK,hk⟩ := (h i).1
    obtain ⟨b,hu⟩ := hK.isBounded.exists_norm_le
    exact ⟨|b|,abs_nonneg _,fun k => ⟨(hu _ (hk k).1).trans (le_abs_self b),
      (hu _ (hk k).2).trans (le_abs_self b)⟩⟩
  choose b hb hB using aux
  refine ⟨∑ i, b i,sum_nonneg (fun i _ => hb i),fun d hd => ?_⟩
  filter_upwards [eventually_all.mpr fun i =>
    (tendsto_zero_iff_norm_tendsto_zero.mp (h i).diff).eventually_le_const hd] with k hk i
  have hle := single_le_sum (f := b) (fun j _ => hb j) (mem_univ i)
  exact ⟨(hB i k).1.trans hle,(hB i k).2.trans hle,hk i⟩

theorem all_coefficients (ht : O.Ten) (h : Higher O) (h₂ : Second O) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) :
    ∃ b ≥ (0:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, CoefPairs O J k d b := by
  let I := ↥(Flow.sm P.L FSp.Δ₀) × Fin 6
  obtain ⟨b,hb,H⟩ := finite_close (ι := I) (fun i k => coef O (O.J k) k i.1.val i.2)
    (fun i k => coef O J k i.1.val i.2) (fun i => coef_all ht h h₂ hj hg
      ((mem_sm_iff P.odd.pos).mp i.1.property).1 i.2)
  refine ⟨b,hb,fun d hd => ?_⟩
  filter_upwards [H d hd] with k hk X hx hn i
  obtain ⟨Y,hy,he⟩ := root O hx hn
  rw [he,he J]
  exact hk (⟨Y,hy⟩,i)

end
end ConformalPhi4.Flow.FC.UV.Coupling
