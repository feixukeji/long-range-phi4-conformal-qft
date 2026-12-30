import ConformalPhi4.UV.Corrections

/-! 引理 compare 的余项读数加上已验证的核漂移和两个系数漂移，
给出 Proposition nonauto 所需的统一误差。 -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

private lemma correction_abs {a b x y u g K C d M : ℝ}
    (h : |a-b| ≤ C*d) (hd : |x-y| ≤ K*d) (hg : |g| ≤ M) :
    |a-b-u^2*(x-y)*g^2| ≤ (C+u^2*K*M^2)*d := by
  rw [add_mul]
  refine (abs_sub _ _).trans (add_le_add h ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg u),abs_of_nonneg (sq_nonneg g)]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hd (sq_nonneg u))
    (sq_le_sq.mpr (hg.trans (le_abs_self _))) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans hd))
  exact he.trans_eq (by ring)

lemma scaled_max {a b r w x y z v C H K d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hw : 0 < w) (hd : 0 ≤ d)
    (hx : |x| ≤ C*d) (hy : |y| ≤ C*d) (hz : z ≤ H*d) (hv : v ≤ K*d) :
    max |y/b| (max |x/a| (max (z/r) (v/w))) ≤
      max (C/b) (max (C/a) (max (H/r) (K/w))) * d := by
  rw [max_mul_of_nonneg _ _ hd,max_mul_of_nonneg _ _ hd,max_mul_of_nonneg _ _ hd,
    abs_div,abs_of_pos hb,abs_div,abs_of_pos ha,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact max_le_max (div_le_div_of_nonneg_right hy hb.le)
    (max_le_max (div_le_div_of_nonneg_right hx ha.le)
      (max_le_max (div_le_div_of_nonneg_right hz hr.le) (div_le_div_of_nonneg_right hv hw.le)))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {O : Orbit P ε} {J : O.S.rg.Shell} {D : DCutoff} {t : ℝ → ℝ}

theorem JetComparison.step (hc : JetComparison O J) (h : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) : StepComparison O J := by
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨W,_,hw⟩ := h.kernel hg
  obtain ⟨K,_,hb⟩ := h.coefficients hg
  let s := O.S.rg
  let B := C + s.q^2 * K * s.gMax^2
  let T := max (B/s.b) (max (B/s.a) (max (C/s.r) (W/s.cw)))
  let v := fun k => (O.J k).flow.f (O.u k) - J.flow.f (O.u k)
  refine ⟨max (s.size (v 0)) T,fun k => ?_⟩
  change s.size (v k) ≤ max _ T * s.decay k
  by_cases hk : k = 0
  · subst k; rw [RG.decay,mul_zero,pow_zero,inv_one,mul_one]; exact le_max_left _ _
  have hd := (s.decay_unit k).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc k hk
  have hm := (s.quartic_size O.S.scales.box
    (u := O.u k) ((O.crit.box k).trans (by norm_num))).2.2
  obtain ⟨he,he',he''⟩ := Step.coordinates (O.J k) J (O.u k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
  refine scaled_max s.ap s.bp s.rp s.wp hd (x := (v k).1) (y := (v k).2.1)
    (z := ‖(v k).2.2.1‖) (v := ‖(v k).2.2.2‖) ?_ ?_ ?_ ?_
  · unfold v
    rw [he]
    exact correction_abs h₁ (hb k hk).1 hm
  · unfold v
    rw [he']
    exact correction_abs h₂ (hb k hk).2 hm
  · change ‖(O.J k).flow.U (O.u k) - J.flow.U (O.u k)‖ ≤ _
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hd)).mp
    rw [Step.norm_sub _ _ (O.adm k)]
    exact max_le h₃ h₄
  · unfold v
    rw [he'']
    exact hw _ hk

/-- 比较只在真实磨光轨道上要求十阶到九阶的误差估计。 -/
def BulkEstimate (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, O.S.D.g = t ε • D.bump → O.Ten →
    ∀ (ht : 0 < t ε) (J : O.S.rg.Shell), ReferenceShell O (bump D (t ε) ht) J →
      JetComparison O J

theorem BulkEstimate.convergence (h : BulkEstimate D t P) (hp : ComparisonPlan P)
    (hm : Matched D t N) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, O.S.D.g = t ε • D.bump →
      ∀ ht : 0 < t ε, O.Ten ∧ ∃ J, ReferenceShell O (bump D (t ε) ht) J ∧
        (∃ u, Path O J u) ∧ Approaches O J := by
  filter_upwards [h,trajectories hp hm] with ε h₁ h₂
  intro O hg ht
  obtain ⟨hT,J,hJ,hu,hc⟩ := h₂ O hg ht
  exact ⟨hT,J,hJ,hu,hc ((h₁ O hg hT ht J hJ).step hJ hg)⟩

end
end ConformalPhi4.Flow.FC.UV
