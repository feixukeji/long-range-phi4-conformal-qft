import ConformalQFT.BridgeCoordinates

/-! The autonomous trajectory starting from a bare quartic in the
lattice-limit decomposition. The last statement compares it in the
reference norm with the fixed point that the mesh selects. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss

lemma box_iff (s : RG) (x : s.Point) (b : ℝ) :
    s.size x ≤ b ↔ |x.1| ≤ b*s.a ∧ |x.2.1| ≤ b*s.b ∧
      ‖x.2.2.1‖ ≤ b*s.r ∧ ‖x.2.2.2‖ ≤ b*s.cw := by
  change max |x.2.1/s.b| (max |x.1/s.a| (max (‖x.2.2.1‖/s.r) (‖x.2.2.2‖/s.cw))) ≤ _ ↔ _
  simp only [max_le_iff,abs_div,abs_of_pos s.ap,abs_of_pos s.bp,div_le_iff₀ s.ap,
    div_le_iff₀ s.bp,div_le_iff₀ s.rp,div_le_iff₀ s.wp]
  tauto

theorem bare_orbit {s : RG} {d K C : ℝ} (J : s.Shell)
    (hb : s.Budget J.av d K C) (hs : SmallK s.L s.ε K C) :
    ∃ m, let z := fun n : ℕ => J.flow.f^[n] (0,m,0,0)
         ∀ k, s.size (z k) ≤ 1/4 ∧ |(z k).1| ≤ 1/16*s.a ∧ |(z k).2.1| ≤ C*s.ε^2 := by
  have hbk := RG.concreteBK (fun _ => J) hb (fun k => by
    rw [sub_self,abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans hb.ref) (s.decay_unit k).1)
  obtain ⟨m,ht,hg,hm,_⟩ := lemma_14_3_a hbk hb.large hs (g₀ := 0)
    (by rw [abs_zero]; exact mul_nonneg (by norm_num) s.ap.le)
  have he (k) : J.flow.f^[k] (0,m,0,0) = NonAuto.orb (fun _ => J.flow.f) (0,m,0,0) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',NonAuto.orb,ih]
  refine ⟨m,?_⟩
  intro z k
  unfold z
  rw [he]
  exact ⟨ht _,hg _,by simpa only [Real.rpow_two] using! hm k⟩

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε b : ℝ}
    (A : D.Dynamics P ε) (hb : 0 < b)

def Trajectory (J : A.S.rg.Shell) (x : ℕ → A.S.rg.Point) :=
  ∀ k, A.S.rg.size (x k) ≤ 1/4 ∧ J.flow.f (x k) = x (k+1)

lemma recenter_dist (hr : A.S.rg.h ≤ (enlarged A hb).h)
    (x y : (enlarged A hb).Point) :
    A.S.rg.size (recenter A hb hr x - recenter A hb hr y) ≤ (enlarged A hb).size (x-y) := by
  have h := (enlarged A hb).coord (x-y)
  rw [box_iff]
  refine ⟨?_,h.2.1,?_,h.2.2.2⟩
  · change |b+x.1-A.S.rg.gbar-(b+y.1-A.S.rg.gbar)| ≤ _
    rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub]
    exact h.1
  exact (rem_le A hb hr (x-y)).trans h.2.2.1

theorem start_orbit (hgap : |b-A.S.rg.gbar| ≤ 1/32*A.S.rg.a)
    (J : (enlarged A hb).Shell) (I : A.S.rg.Shell)
    (hd : J.D.cov = I.D.cov) (hm : J.M.P = I.M.P) (hv : J.v = I.v)
    (hbudget : (enlarged A hb).Budget J.av P.cap P.K P.C)
    (u : (enlarged A hb).Point) (hu : (enlarged A hb).size u ≤ 1/4) (hfix : J.flow.f u = u) :
    ∃ (m : ℝ) (x : ℕ → A.S.rg.Point) (v : A.S.rg.Point),
      x 0 = A.start b m ∧ Trajectory A I x ∧
      (∀ k, |(x k).1| ≤ 1/8*A.S.rg.a ∧ |(x k).2.1| ≤ P.C*ε^2) ∧
      A.S.rg.input v = (enlarged A hb).input u ∧
      Tendsto (fun n => A.S.rg.size (x n-v)) atTop (𝓝 0) := by
  let s := enlarged A hb
  have hr := radius_compare A hb hgap
  obtain ⟨m,h⟩ := bare_orbit J hbudget A.S.small.orb
  let z (n : ℕ) := J.flow.f^[n] (0,m,0,0)
  let x (n) := recenter A hb hr (z n)
  have hx (k) : A.S.rg.size (x k) ≤ 1/4 ∧ |(x k).1| ≤ 1/8*A.S.rg.a :=
    recenter_size A hb hr hgap (h k).1 (h k).2.1
  refine ⟨m,x,recenter A hb hr u,?_,fun k => ⟨(hx k).1,?_⟩,fun k =>
    ⟨(hx k).2,(h k).2.2⟩,recenter_input A hb hr u,?_⟩
  · apply Moving.input_injective
    rw [show x 0 = recenter A hb hr (0,m,0,0) from rfl,recenter_input]
    change _ = A.S.rg.input (A.path b m 0)
    rw [DCutoff.Dynamics.Critical.initial]
    have hw : toWeighted (0 : realKernelSpace).val = 0 := by
      apply weighted_ext; rw [toWeighted_data]; rfl
    simp only [RG.input,hw,Complex.ofReal_zero,add_zero]; rfl
  · have hi := s.input_adm hbudget.box ((h k).1.trans (by norm_num))
    have hi' := A.S.rg.input_adm A.budget.box ((hx k).1.trans (by norm_num))
    unfold x z
    rw [Function.iterate_succ_apply']
    exact (recenter_step A hb hr hd hm hv hi hi').symm
  have he (k : ℕ) : J.flow.f^[k] u = u := Function.iterate_fixed hfix k
  have hs := J.autonomous_contraction hbudget A.small
    (u := (0,m,0,0)) (v := u) (fun k => (h k).1) (fun k => by rw [he]; exact hu)
  have h₁ : 0 ≤ 1-ε := by linarith [A.S.small.range.2]
  have h₂ : 1-ε < 1 := sub_lt_self _ A.S.small.range.1
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).mul_const (s.size ((0,m,0,0)-u))
  rw [zero_mul] at hl
  refine squeeze_zero (fun _ => A.S.rg.size_nn _) (fun n => ?_) hl
  have hi := hs n
  rw [he] at hi
  exact (recenter_dist A hb hr (z n) u).trans hi

end
end ConformalQFT.Lattice.Bridge
