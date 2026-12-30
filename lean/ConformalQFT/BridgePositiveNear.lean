import ConformalQFT.BridgePositiveReference
import ConformalQFT.ShellWeighted

/-! Near the origin we compare the masses removed from the two unit
measures. A single fixed dilation of the shorter interval suffices,
since `F` stays positive there. -/
namespace ConformalQFT.Lattice.Shell.Bridge
open MeasureTheory Set Filter Topology ConformalPhi4
open scoped Real SchwartzMap Pointwise
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200

variable {F : 𝓢(ℝ,ℝ)} {s r L a lo : ℝ}

lemma unit_mass (hs : s ∈ Ioo (0:ℝ) 1) (hn : (∫ x in Ioi (0:ℝ), x * F x^2) = 1) :
    (∫ x in Ioi (0:ℝ), ray s (profile F s) x) = 1 := by
  have h := (profile_partition hs one_pos F.continuous.measurable hn).2
  rw [one_pow,Real.one_rpow] at h
  refine Eq.trans ?_ h
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [ray,Real.rpow_sub_one (ne_of_gt hx),div_mul_eq_mul_div,mul_one]

lemma unit_split {f : ℝ → ℝ} (hf : (∫ x in Ioi (0:ℝ), f x) = 1) (hr : 0 ≤ r) :
    (∫ x in Ioi r, f x) = 1 - ∫ x in Ioc 0 r, f x := by
  have hi : IntegrableOn f (Ioi 0) := Integrable.of_integral_ne_zero (hf.trans_ne one_ne_zero)
  rw [eq_sub_iff_add_eq,add_comm,← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hr)),Ioc_union_Ioi_eq_Ioi hr,hf]

private lemma short_compare {f g : ℝ → ℝ} {A : ℝ} (hA : 0 < A) (hL : A ≤ L)
    (hr : 0 < r) (hf : (∫ x in Ioi (0:ℝ), f x) = 1)
    (hg : (∫ x in Ioi (0:ℝ), g x) = 1) (hp : ∀ x > 0, 0 ≤ g x)
    (hb : ∀ x ∈ Ioc 0 r, f x ≤ A * g (A*x)) :
    (∫ x in Ioi (L*r), g x) ≤ ∫ x in Ioi r, f x := by
  have hi : IntegrableOn f (Ioi 0) := Integrable.of_integral_ne_zero (hf.trans_ne one_ne_zero)
  have hj : IntegrableOn g (Ioi 0) := Integrable.of_integral_ne_zero (hg.trans_ne one_ne_zero)
  have hk : IntegrableOn (fun x => g (A*x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g _ hA).mpr (by rwa [mul_zero])
  have he := Measure.setIntegral_comp_smul_of_pos volume g (Ioc 0 r) hA
  rw [Module.finrank_self,pow_one,LinearOrderedField.smul_Ioc hA,mul_zero,smul_eq_mul] at he
  have he' : (∫ x in Ioc 0 r, A * g (A*x)) = ∫ x in Ioc 0 (A*r), g x := by
    rw [integral_const_mul]
    exact (congrArg (A * ·) he).trans (mul_inv_cancel_left₀ hA.ne' _)
  rw [unit_split hg (mul_pos (hA.trans_le hL) hr).le,unit_split hf hr.le]
  apply sub_le_sub_left
  refine (setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
    ((hk.mono_set Ioc_subset_Ioi_self).const_mul A) measurableSet_Ioc hb).trans (he'.trans_le ?_)
  exact setIntegral_mono_set (hj.mono_set Ioc_subset_Ioi_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hp x hx.1)
    (ae_of_all _ fun _ hx => ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right hL hr.le)⟩)

theorem near (h₀ : 0 < F 0) (hn : (∫ x in Ioi (0:ℝ), x * F x^2) = 1)
    (hlo : 0 < lo) :
    ∃ A ≥ (1:ℝ), ∃ d > (0:ℝ), ∀ L ≥ A, ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ a ≥ lo,
    (∫ x in Ioi (0:ℝ), ray s (square F a) x) = 1 →
    ∀ r ∈ Ioc (0:ℝ) d, (∫ x in Ioi (L*r), ray s (square F a) x) ≤
      ∫ x in Ioi r, ray s (profile F s) x := by
  obtain ⟨C,hC,hp⟩ := profile_decay F 0
  have hv := F.continuous.continuousAt (x := 0) |>.eventually_const_lt (half_lt_self h₀)
  obtain ⟨α,hα,hf⟩ := Metric.eventually_nhds_iff.mp hv
  let b := lo * (F 0/2)
  have hpos : 0 < b := mul_pos hlo (half_pos h₀)
  let A := max 1 (C/b^2)
  have hA : 1 ≤ A := le_max_left ..
  have hA' := zero_lt_one.trans_le hA
  have hbound : C ≤ A * b^2 := (div_le_iff₀ (sq_pos_of_pos hpos)).mp (le_max_right ..)
  refine ⟨A,hA,α/2/A,by positivity,fun L hL s hs a ha hg r hr => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine short_compare hA' hL hr.1 (unit_mass hs' hn) hg
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le _) (sq_nonneg _)) ?_
  intro x hx
  have hx' := hx.1
  have hax : 0 < A*x := mul_pos hA' hx'
  have hlow : F 0/2 < F (A*x) := hf (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hax]
    linarith [(le_div_iff₀ hA').mp (hx.2.trans hr.2)])
  have hb : b ≤ a * F (A*x) :=
    mul_le_mul ha hlow.le (half_pos h₀).le (hlo.trans_le ha).le
  have h₁ : profile F s x ≤ A * square F a (A*x) := by
    have h := hp s hs x hx'.le
    rw [pow_zero,mul_one] at h
    exact (h.trans hbound).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos.le hb 2) hA'.le)
  have h₂ : x^(2*s-1) ≤ (A*x)^(2*s-1) :=
    Real.rpow_le_rpow hx'.le (le_mul_of_one_le_left hx'.le hA) (by linarith [hs.1])
  rw [ray,ray,mul_left_comm A]
  exact mul_le_mul h₂ h₁ (profile_nonneg hs' F x) (Real.rpow_nonneg hax.le _)

end
end ConformalQFT.Lattice.Shell.Bridge
