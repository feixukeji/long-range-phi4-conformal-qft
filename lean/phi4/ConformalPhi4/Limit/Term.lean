import ConformalPhi4.Limit.LocalLimit

/-! B9 每个相容族的支配收敛，外场固定。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Reblock Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {X Z : Finset Blk} {j : E3 → ℝ}
  {w : Index A → Data A}

abbrev color (A : D.Dynamics P ε) (k : ℕ) (φ : Fld A Z) (j : E3 → ℝ)
    (w : Index A → Data A) (i : Index A) :=
  colored A i.2.val.1 i.2.val.2 (i.1+k) φ j (w i)

abbrev noise (A : D.Dynamics P ε) (k : ℕ) (φ : Fld A Z) (i : Index A) :=
  noiseP A i.2.val.1 i.2.val.2 (i.1+k) φ

lemma stable_at {l : Blk} (hc : A.Critical g μ) (he : P.A*ε ≤ 1)
    (k : ℕ) {t : ℝ} (ht : t = (A.J.D.C : E3 → ℝ) 0 ∨ t = ctAt P.L ε A.J.D.cov)
    (φ : Fld A {l}) :
    ‖Complex.exp (-potential Set.univ (A.input g μ k).g (A.input g μ k).m t φ)‖ ≤ 2 := by
  have hl : ∀ x ∈ ({l} : Finset Blk), x.lev = l.lev := by simp
  have h := A.local_est.stability {l} l.lev hl (blockRegion {l}) (region_meas _)
    (Set.Subset.refl _) _ _ (hc.couplings he k)
  have hv : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l})
      (potential (hσ := A.S.rg.hσ) (X := {l}) Set.univ (A.input g μ k).g (A.input g μ k).m t) := by
    rw [← potential_full]
    rcases ht with rfl|rfl
    · exact h.1
    · rw [ctAt,show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
      exact h.2.1
  let U := fun ψ : Fld A {l} => Complex.exp
    (-potential Set.univ (A.input g μ k).g (A.input g μ k).m t ψ)
  have hu : Regular U := ((A.trace_bound hl).potential_regular MeasurableSet.univ _ _ _).neg.exp
  obtain ⟨K,hK⟩ := hu
  have hs := value_le_zero (K.shift φ) A.S.rg.h
  rw [zeroFieldNorm,fieldJet_shift,add_zero] at hs
  simp only [Activity.shift,add_zero,hK] at hs
  have hq : 0 ≤ quarticOn (blockRegion {l}) φ := sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity
  apply (ENNReal.ofReal_le_ofReal_iff zero_le_two).mp
  refine hs.trans ((stableJet hv φ).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [card_singleton,pow_one]
  exact mul_le_of_le_one_right zero_le_two (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num))) hq))

lemma noise_facts (A : D.Dynamics P ε) (he : P.A*ε ≤ 1) (k : ℕ) (φ : Fld A Z) (l : Blk) :
    (∀ ζ, Converges A fun i => noise A k φ i l ζ) ∧
    (∀ i, Measurable (noise A k φ i l)) ∧ ∀ i ζ, ‖noise A k φ i l ζ‖ ≤ 4 := by
  unfold noise noiseP fineDifference
  by_cases h : up (L := P.L) l ∈ Z
  swap
  · simp only [dif_neg h]
    exact ⟨fun _ => Converges.const _,fun _ => measurable_const,by simp⟩
  let ψ := shrinkField P.odd (scalingDimension ε) (X := {l})
    (fun _ hy => (mem_singleton.mp hy).symm ▸ h) φ
  simp only [dif_pos h,localP]
  refine ⟨fun ζ => ?_,fun i => ?_,fun i ζ => ?_⟩
  · exact (potential_limit (g_limit A k) (m_limit A k) _ _).neg.cexp.sub
      (potential_limit (g_limit A k) (m_limit A k) _ _).neg.cexp
  · obtain ⟨K,hK⟩ := ((A.trace_bound (X := {l}) (i := l.lev) (by simp)).potential_regular
      MeasurableSet.univ (state A k i).g (state A k i).m ((A.J.D.C:E3 → ℝ) 0)).neg.exp
    have hm := K.shift_measurable ψ
    simp only [Activity.shift,hK] at hm
    exact hm.sub measurable_const
  · exact (norm_sub_le _ _).trans ((add_le_add
      (stable_at i.2.property.1 he (i.1+k) (Or.inl rfl) _)
      (stable_at i.2.property.1 he (i.1+k) (Or.inr rfl) _)).trans_eq (by norm_num))

lemma pulled_facts (hw : Controlled A w) (hz : IsPoly P.L 1 Z) (φ : Fld A Z) (X : Finset Blk) :
    (∀ ζ, Converges A fun i => pulled A φ (w i) X ζ) ∧
    (∀ i, Measurable (pulled A φ (w i) X)) ∧
    ∃ B ≥ (0:ℝ), ∀ i ζ, ‖pulled A φ (w i) X ζ‖ ≤ B * major A X ζ := by
  unfold pulled
  by_cases h : ∀ x ∈ X, up (L := P.L) x ∈ Z
  · have hx : Layer X := fun x ht => Nat.succ.inj (hz.2 _ (h x ht))
    simp only [dif_pos h]
    exact ⟨fun _ => (hw X hx).2.1 _,hw.meas hx _ ,(hw X hx).2.2 _⟩
  simp only [dif_neg h]
  exact ⟨fun _ => Converges.const _,fun _ => measurable_const,0,le_rfl,by simp⟩

def factorAt (A : D.Dynamics P ε) (j : E3 → ℝ) (X : Finset Blk) (ζ : Sm) :=
  if origin 0 ∈ X then 1 + |factor A j ζ| else 1

lemma color_facts (he : P.A*ε ≤ 1) (hw : Controlled A w)
    (ha : ∀ i X, origin 0 ∉ X → ∀ φ, w i X φ = 0)
    (k : ℕ) (hz : IsPoly P.L 1 Z) (φ : Fld A Z) (hj : Ward1.BC j) (X : Finset Blk) :
    (∀ ζ, Converges A fun i => color A k φ j w i X ζ) ∧
    (∀ i, Measurable (color A k φ j w i X)) ∧
    ∃ B ≥ (0:ℝ), ∀ i ζ, ‖color A k φ j w i X ζ‖ ≤ B * factorAt A j X ζ * major A X ζ := by
  obtain ⟨h₁,h₂,U,hU,hu⟩ := pulled_facts (bulk_controlled A he k) hz φ X
  obtain ⟨h₃,h₄,V,hV,hv⟩ := pulled_facts hw hz φ X
  refine ⟨fun ζ => (h₁ ζ).add ((Converges.const _).mul (h₃ ζ)),fun i =>
    (h₂ i).add ((Complex.measurable_ofReal.comp (factor_meas A hj)).mul (h₄ i)),
    U+V,by positivity,fun i ζ => ?_⟩
  have hp := major_pos A X ζ
  by_cases h : origin 0 ∈ X
  · rw [factorAt,if_pos h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (add_le_add (hu i ζ) (mul_le_mul_of_nonneg_left (hv i ζ) (abs_nonneg _))).trans ?_
    linarith only [mul_nonneg (mul_nonneg hU (abs_nonneg (factor A j ζ))) hp.le,mul_nonneg hV hp.le]
  · have e : pulled A φ (w i) X ζ = 0 := by unfold pulled; split; exact ha _ _ h _; rfl
    rw [color,colored,e,mul_zero,add_zero,factorAt,if_neg h,mul_one]
    exact (hu i ζ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV) hp.le)

lemma factor_product (A : D.Dynamics P ε) (j : E3 → ℝ) (ζ : Sm) {S : Finset (Finset Blk)}
    (hd : (↑S : Set (Finset Blk)).PairwiseDisjoint id) :
    ∏ X ∈ S, factorAt A j X ζ ≤ 1 + |factor A j ζ| := by
  by_cases h : origin 0 ∈ Polymer.U S
  · obtain ⟨X,hX,hx⟩ := mem_U.mp h
    rw [prod_eq_single_of_mem (f := fun X => factorAt A j X ζ) X hX (fun Y hY h => if_neg
      (fun (hy : origin 0 ∈ Y) => disjoint_left.mp (hd hY hX h) hy hx)),factorAt,if_pos hx]
  rw [prod_eq_one (f := fun X => factorAt A j X ζ) (fun X hX => if_neg (fun hx => h (mem_U.mpr ⟨X,hX,hx⟩)))]
  exact le_add_of_nonneg_right (abs_nonneg _)

end
end ConformalPhi4.Limit
