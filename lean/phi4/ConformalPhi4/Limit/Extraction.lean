import ConformalPhi4.Limit.Remainder

/-! 固定块集上的势与抽取系数。积分的线性在有限测度块上验证，
复方向只出现在有限个标量系数中。 -/
open MeasureTheory Filter Topology Finset
open scoped Pointwise
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {X : Finset Blk} {σ : ℕ} {hσ : 2 ≤ σ}

lemma Converges.div_const {f : Index A → ℂ} (h : Converges A f) (z : ℂ) :
    Converges A (fun i => f i / z) := h.comp (continuous_id.div_const _)

lemma line_limit (A : D.Dynamics P ε) (k : ℕ) (X : Finset Blk) {d : ℕ} (hd : d ≤ 9)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    Converges A fun i => iteratedDeriv d (fun t : ℝ => averagedR A.J.M.P
      (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) ((state A k i).R X) (t • φ)) 0 := by
  by_cases hx : IsPoly P.L 0 X
  · have h := jet_converges A k hx hd
    refine (h.comp (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin d => (BMS.Field A.S.rg.σ A.S.rg.hσ X : Type)) ℂ (fun _ => φ)).continuous).congr
      fun i => ?_
    have he := iteratedDeriv_affine (rem_average A (track A k i).2.2.1 hx).2.1 0 φ hd
    simp only [zero_add] at he
    exact he.symm
  · have he (i) : (state A k i).R X = fun _ => 0 :=
      funext ((i.2.property.1.adm (i.1+k)).support _ hx)
    simp only [he]
    exact Converges.const _

lemma polynomial_limit (n : ℕ) (ct : ℝ) (j : Fin 6)
    {g m c d e : Index A → ℂ} {a : Index A → Fin 3 → ℂ}
    (hg : Converges A g) (hm : Converges A m) (hc : Converges A c)
    (hd : Converges A d) (he : Converges A e)
    (ha : ∀ ν, Converges A (fun i => a i ν)) :
    Converges A fun i => remainderCoefficients n (g i) (m i) ct (c i) (d i) (e i) (a i) j := by
  have h0 := ((((Converges.const 3).mul hg).mul (Converges.const ((ct:ℂ)^2))).sub
      (hm.mul (Converges.const (ct:ℂ))))
  have hpre := ((Converges.const (n:ℂ)).mul h0).cexp.div_const n
  have h2 := (Converges.const (2 * (n:ℂ))).mul
    (hm.sub (((Converges.const 6).mul hg).mul (Converges.const (ct:ℂ))))
  have h4 := (Converges.const (24 * (n:ℂ))).mul hg
  fin_cases j
  · exact (hpre.div_const 24).mul (((he.add (((Converges.const 6).mul hd).mul h2)).add
      (hc.mul h4)).add (((Converges.const 3).mul hc).mul (h2.pow 2)))
  · exact (hpre.div_const 2).mul (hd.add (hc.mul h2))
  · exact hpre.mul (ha 0)
  · exact hpre.mul (ha 1)
  · exact hpre.mul (ha 2)
  · exact hpre.mul hc

set_option maxHeartbeats 1500000 in
lemma stepR_limit (A : D.Dynamics P ε) (k : ℕ) (X : Finset Blk) (j : Fin 6) :
    Converges A fun i => stepRCoef P.L ε A.J.D.cov A.J.M.P (state A k i) X j := by
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ X
  let u := R (cst 1)
  let v := fun ν => R (crdF ν (bar X ν))
  let J := fun i d φ => iteratedDeriv d (fun t : ℝ => averagedR A.J.M.P
    (fun ζ => R ζ) ((state A k i).R X) (t • φ)) 0
  let m := fun i ν => (J i 2 (u+v ν) - J i 2 u - J i 2 (v ν)) / 2
  have hm (ν) : Converges A (fun i => m i ν) :=
    (((line_limit A k X (d := 2) (by decide) (u+v ν)).sub
      (line_limit A k X (d := 2) (by decide) u)).sub
        (line_limit A k X (d := 2) (by decide) (v ν))).div_const _
  let ct := (P.L:ℝ)^(-(3-ε)/2) * (A.J.D.Cp : E3 → ℝ) 0
  have H := polynomial_limit X.card ct j (a := m) (g_limit A k) (m_limit A k)
    (line_limit A k X (d := 0) (by decide) u)
    (line_limit A k X (d := 2) (by decide) u)
    (line_limit A k X (d := 4) (by decide) u) hm
  exact H.congr (fun i => rfl)

lemma F₀_limit (A : D.Dynamics P ε) (k : ℕ) (W : Finset Blk) (l : Blk) :
    Converges A fun i => stepF₀ P.L ε A.J.D.cov A.J.M.P (state A k i) W l := by
  unfold stepF₀ extractF₀ wickConstant
  refine Converges.add ?_ (Converges.sum _ fun X _ => Converges.sum _ fun x _ => ?_)
  · exact ((Converges.const _).mul (((Converges.const _).mul (g_limit _ _)).pow 2)).mul (Converges.const _)
  · exact ((stepR_limit _ _ _ _).add ((Converges.const _).mul (stepR_limit _ _ _ _))).add
      ((Converges.const _).mul (stepR_limit _ _ _ _))

lemma poly_integrable {x : Blk} {u : E3 → ℝ} {v : Fin 3 → E3 → ℝ}
    (hu : ContinuousOn u (cube x.pos)) (hv : ∀ ν, ContinuousOn (v ν) (cube x.pos))
    (a : Fin 6 → ℂ) :
    IntegrableOn (fun z => extractionPolynomial a (u z) (fun ν => v ν z)) (cb x) := by
  refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (cube_compact _) ?_) cb_sub_cube
  unfold extractionPolynomial
  fun_prop

lemma poly_integral_limit {x : Blk} {u : E3 → ℝ} {v : Fin 3 → E3 → ℝ}
    (hu : ContinuousOn u (cube x.pos)) (hv : ∀ ν, ContinuousOn (v ν) (cube x.pos))
    {a : Index A → Fin 6 → ℂ} (ha : ∀ j, Converges A (fun i => a i j)) :
    Converges A fun i => ∫ z in cb x, extractionPolynomial (a i) (u z) (fun ν => v ν z) := by
  let P := fun (b : Fin 6 → ℂ) z => extractionPolynomial b (u z) (fun ν => v ν z)
  let T : (Fin 6 → ℂ) →ₗ[ℂ] ℂ := {
    toFun b := ∫ z in cb x, P b z
    map_add' := by
      intro c d
      rw [← integral_add (poly_integrable hu hv c) (poly_integrable hu hv d)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [P,extractionPolynomial,Pi.add_apply,Fin.sum_univ_three]; ring
    map_smul' := by
      intro c d
      rw [RingHom.id_apply,← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [P,extractionPolynomial,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]; ring }
  choose z hz using ha
  have ht : Converges A a := ⟨z,tendsto_pi_nhds.mpr hz⟩
  exact ht.comp T.continuous_of_finiteDimensional

lemma F₁_limit (A : D.Dynamics P ε) (k : ℕ) (W : Finset Blk) (l : Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) :
    Converges A fun i => stepF₁ P.L ε A.J.D.cov A.J.M.P (state A k i) W l φ := by
  unfold stepF₁ extractF₁
  refine Converges.sub (Converges.add ?_ ?_) (F₀_limit A k W l)
  · unfold extractQ
    exact (((Converges.const _).mul (g_limit _ _)).pow 2).mul (Converges.const _)
  · unfold localExtractR
    refine Converges.sum _ fun X _ => Converges.sum _ fun x hx => ?_
    have hm : Set.MapsTo (fun z : E3 => (P.L:ℝ)⁻¹ • z) (cube x.pos) (cube l.pos) := by
      intro y hy
      rw [← (mem_filter.mp hx).2]
      exact shrink_cube P.odd x ⟨_,hy,rfl⟩
    have h (a) : ContinuousOn
        (fun z => fieldTrace φ ⟨l,mem_singleton_self _⟩ a ((P.L:ℝ)⁻¹ • z)) (cube x.pos) :=
      ((fieldHasTraces φ).1 _ a).1.comp (continuous_const_smul _).continuousOn hm
    exact poly_integral_limit (v := fun ν z =>
      (P.L:ℝ)^(-scalingDimension ε-1) * blockPartial φ ν ((P.L:ℝ)⁻¹ • z))
      (continuousOn_const.mul (h (zeroIndex 2))) (fun ν => continuousOn_const.mul (h _))
      (stepR_limit A k X)

lemma potential_limit {g m : Index A → ℂ} (hg : Converges A g) (hm : Converges A m)
    (c : ℝ) (φ : BMS.Field σ hσ X) :
    Converges A fun i => potential Set.univ (g i) (m i) c φ := by
  unfold potential
  simp only [Set.univ_inter]
  refine Converges.sum _ fun x _ => ?_
  let u := fieldTrace φ x (zeroIndex 2)
  have hu : ContinuousOn u (cube x.val.pos) := ((fieldHasTraces φ).1 x (zeroIndex 2)).1
  have hi (j : ℝ → ℝ) (hj : Continuous j) :
      IntegrableOn (fun z => (j (u z):ℂ)) (cb x.val) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hj.comp_continuousOn hu)).integrableOn_compact
      (cube_compact _)).mono_set cb_sub_cube
  have h₁ := hi (wick4 c) (by unfold wick4; fun_prop)
  have h₂ := hi (wick2 c) (by unfold wick2; fun_prop)
  refine ((hg.mul (Converges.const (∫ z in cb x.val, (wick4 c (u z):ℂ)))).add
    (hm.mul (Converges.const (∫ z in cb x.val, (wick2 c (u z):ℂ))))).congr fun i => ?_
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul _) (h₂.const_mul _)]

end
end ConformalPhi4.Limit
