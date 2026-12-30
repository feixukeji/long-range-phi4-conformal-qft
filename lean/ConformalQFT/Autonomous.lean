import ConformalQFT.WeakRecursion
import ConformalPhi4.TheoremDContraction

/-! Endpoint comparison of two bounded bi-infinite solutions of the
autonomous equations, using the actual real critical-flow coordinates. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option Elab.async false

def Quarter (s : RG) (v : s.Input) :=
  ∃ x : s.Point, s.size x ≤ 1/4 ∧ s.input x = v

lemma input_injective (s : RG) : Function.Injective s.input := by
  intro x y h
  have hg := congrArg StepInput.g h
  have hm := congrArg StepInput.m h
  have hw := congrArg StepInput.w h
  have hr := congrArg StepInput.R h
  simp only [RG.input,add_right_inj,Complex.ofReal_inj] at hg hm hw
  refine Prod.ext hg (Prod.ext hm (Prod.ext (Subtype.ext hr) (Subtype.ext (Subtype.ext ?_))))
  exact (toWeighted_data _).symm.trans ((congrArg WeightedKernels.data hw).trans (toWeighted_data _))

lemma quarter_of_bounds (s : RG) (v : s.Input) (hgr : v.g.im = 0) (hmr : v.m.im = 0)
    (hg : ‖v.g-(s.gbar:ℂ)‖ ≤ 1/4*s.a) (hm : ‖v.m‖ ≤ 1/4*s.b)
    (hr : RemainderClass s.L 0 s.h s.κ s.t v.R)
    (hf : globalFieldNorm s.L 0 0 s.h s.κ v.R ≤ ENNReal.ofReal (1/4*s.ε^(rB-2)))
    (hz : globalZeroNorm s.L 0 0 s.t v.R ≤ ENNReal.ofReal (1/4*s.r))
    (hwr : RealKernelData v.w.data) (hw : v.w.kernelNorm ≤ 1/4*s.cw) :
    Quarter s v := by
  let w : realKernelSpace := ⟨ofWeighted v.w,hwr⟩
  let R : s.Rem := ⟨v.R,hr⟩
  have h₀ : (↑v.g.re:ℂ) = v.g := Complex.ext rfl (by rw [Complex.ofReal_im,hgr])
  have h₁ : (↑v.m.re:ℂ) = v.m := Complex.ext rfl (by rw [Complex.ofReal_im,hmr])
  refine ⟨(v.g.re-s.gbar,v.m.re,R,w),?_,?_⟩
  · have hr' : ‖R‖ ≤ 1/4*s.r := by
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) s.rp.le),s.norm_rem]
      refine max_le ((mul_le_mul_of_nonneg_left hf zero_le).trans_eq ?_) hz
      rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_left_comm,← Real.rpow_two,
        ← Real.rpow_add s.pos,add_sub_cancel]
    have hw' : ‖w‖ ≤ 1/4*s.cw := (norm_ofWeighted v.w).trans_le hw
    have hg' : |v.g.re-s.gbar| ≤ 1/4*s.a := by
      simpa only [Complex.sub_re,Complex.ofReal_re] using
        (Complex.abs_re_le_norm _).trans hg
    have hm' := (Complex.abs_re_le_norm _).trans hm
    change max |v.m.re / s.b|
      (max |(v.g.re-s.gbar)/s.a| (max (‖R‖ / s.r) (‖w‖ / s.cw))) ≤ _
    rw [abs_div,abs_div,abs_of_pos s.bp,abs_of_pos s.ap]
    exact max_le ((div_le_iff₀ s.bp).mpr hm') (max_le ((div_le_iff₀ s.ap).mpr hg')
      (max_le ((div_le_iff₀ s.rp).mpr hr') ((div_le_iff₀ s.wp).mpr hw')))
  · simp only [RG.input,w,R,Complex.ofReal_sub,h₀,h₁,add_sub_cancel,toWeighted_ofWeighted]

def advanceRG {s : RG} (J : s.Shell) (v : s.Input) : s.Input :=
  { J.step v with R := relabelRemainder s.L 0 1 (J.step v).R }

variable {s : RG} {D K C : ℝ} {J : s.Shell}

lemma lift_orbit (b : s.Box) (v : ℤ → s.Input)
    (h : ∀ i, Quarter s (v i) ∧ advanceRG J (v i) = v (i+1)) :
    ∃ x : ℤ → s.Point, (∀ i, s.size (x i) ≤ 1/4 ∧ s.input (x i) = v i) ∧
      ∀ (i : ℤ) (n : ℕ), J.flow.f^[n] (x i) = x (i+n) := by
  choose x hx using fun i => (h i).1
  have hstep (i : ℤ) : J.flow.f (x i) = x (i+1) := by
    apply input_injective
    have ha := s.input_adm b ((hx i).1.trans (by norm_num : (1:ℝ)/4 ≤ 1))
    rw [J.flow_eq ha,(hx (i+1)).2,← (h i).2,← (hx i).2]
    rfl
  refine ⟨x,hx,fun i n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,hstep,Nat.cast_succ,add_assoc]

theorem autonomous_unique (B : s.Budget J.av D K C)
    (hs : Small s.L s.ε (max (4*K) C) C)
    (v v' : ℤ → s.Input)
    (h : ∀ i, Quarter s (v i) ∧ advanceRG J (v i) = v (i+1))
    (h' : ∀ i, Quarter s (v' i) ∧ advanceRG J (v' i) = v' (i+1)) (i j : ℤ) :
    v i = v' j := by
  obtain ⟨x,hx,hu⟩ := lift_orbit B.box v h
  obtain ⟨y,hy,hv⟩ := lift_orbit B.box v' h'
  have hp : 0 ≤ 1-s.ε := by linarith [hs.half]
  have hq : 1-s.ε < 1 := sub_lt_self _ s.pos
  have hb (n : ℕ) : s.size (x i - y j) ≤ (1-s.ε)^n * (1/2) := by
    have hu' (m : ℕ) : s.size (J.flow.f^[m] (x (i-n))) ≤ 1/4 := by
      rw [hu]; exact (hx _).1
    have hv' (m : ℕ) : s.size (J.flow.f^[m] (y (j-n))) ≤ 1/4 := by
      rw [hv]; exact (hy _).1
    have ht := (J.autonomous_contraction B hs hu' hv' n).trans
      (mul_le_mul_of_nonneg_left (s.size_sub (hy _).1 (hx _).1) (pow_nonneg hp _))
    rwa [hu,hv,sub_add_cancel,sub_add_cancel] at ht
  have ht := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).mul_const (1/2)) hb
  rw [zero_mul] at ht
  have he : x i = y j := by
    apply sub_eq_zero.mp
    exact s.size_eq_zero (le_antisymm ht (s.size_nn _))
  rw [← (hx i).2,← (hy j).2,he]

end
end ConformalQFT.Lattice.Moving
