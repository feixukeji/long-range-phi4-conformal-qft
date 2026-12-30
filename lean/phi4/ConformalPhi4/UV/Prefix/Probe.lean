import ConformalPhi4.UV.Prefix.Root
import ConformalPhi4.UV.Background

/-! 支在中心块内部的光滑背景。它的所有周期副本在中心胞腔中
只留下原来的一个，因而裸势的变化只在一个剩余类上出现。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Tiling BMS Volume Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {a : ℕ} [NeZero a] {D : DCutoff} {t : ℝ}

def central : Finset Blk := {block 0 0}

lemma central_level : Level central := by simp [central,block,Level]
lemma project_central (a : ℕ) : project a central = {0} := by
  have hz : reduce a 0 = 0 := by ext; simp [reduce]
  simp [central,project,block,hz]

lemma probe_confined (D : DCutoff) (t : ℝ) : Confined central (t • D.bump) := by
  intro x hx
  refine ⟨block 0 0,mem_singleton_self _,mem_cube.mpr fun i => ?_⟩
  have hn : ‖euclid x‖ ≤ 1/2 := le_of_not_gt fun h =>
    (right_ne_zero_of_mul (show t * D.g (euclid x) ≠ 0 from hx)) (D.support _ h)
  simpa [block] using (PiLp.norm_apply_le (euclid x) i).trans hn

lemma probe_periodic (a : ℕ) [NeZero a] (D : DCutoff) (t : ℝ) :
    probeAt D t a ∈ periodicSet a := wrap_periodic _

lemma probe_cell (ha : 3 ≤ a) (D : DCutoff) (t : ℝ) {x : R3} (hx : x ∈ cell a) :
    eval (probeAt D t a) x = t * D.g x := by
  change (∑' z : Volume.Grid, ((t • D.bump : Sm) : E3 → ℝ)
    (WithLp.ofLp x + DCutoff.move a z)) = _
  rw [tsum_eq_single (0:Volume.Grid)]
  · have hz : DCutoff.move a 0 = 0 := by
      ext i; change (a:ℝ)*((0:Volume.Grid) i:ℝ) = 0; simp
    rw [hz,add_zero]; rfl
  intro z hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hv : (1:ℝ) ≤ |(z i:ℝ)| := by
    have : 1 ≤ |z i| := by change z i ≠ 0 at hi; have := abs_pos.mpr hi; omega
    exact_mod_cast this
  have hy : 1/2 < ‖euclid (WithLp.ofLp x + DCutoff.move a z)‖ := by
    refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ i)
    change 1/2 < |x i + (a:ℝ)*(z i:ℝ)|
    have hr := abs_le.mpr (show -(a/2:ℝ) ≤ x i ∧ x i ≤ a/2 from
      ⟨(hx i).1,(hx i).2.le⟩)
    have hh := abs_sub (x i + (a:ℝ)*(z i:ℝ)) (x i)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg a)] at hh
    nlinarith
  exact (congrArg (t * ·) (D.support _ hy)).trans (mul_zero _)

omit [NeZero a] in
lemma pa_on_cube {x : Volume.Grid} {φ ψ : Sm}
    (h : ∀ y ∈ cube x, (φ:E3 → ℝ) y = (ψ:E3 → ℝ) y) (b : MultiIndex) :
    ∀ y ∈ cube x, (pa b φ:E3 → ℝ) y = (pa b ψ:E3 → ℝ) y := by
  let l := block 0 x
  have he : cube x = closure (cubeInterior l) := (closure_cubeInterior l).symm
  have hz : ∀ y ∈ cubeInterior l, ((φ-ψ:Sm):E3 → ℝ) y = 0 := fun y hy =>
    sub_eq_zero.mpr (h y (he.symm ▸ subset_closure hy))
  have hd := pa_loc (cubeInterior_open l) b hz
  rw [map_sub] at hd
  change cube x ⊆ {y | (pa b φ : E3 → ℝ) y = (pa b ψ : E3 → ℝ) y}
  rw [he]
  exact closure_minimal (fun y hy => sub_eq_zero.mp (hd y hy))
    (isClosed_eq (sm_cont _) (sm_cont _))

def probeSize (D : DCutoff) (t : ℝ) := max 1 (C2 0 (t • D.bump))
def probeReg (D : DCutoff) (t κ : ℝ) :=
  largeReg κ (restrictSmooth 6 (by decide) central (t • D.bump))

lemma probe_dir (ha : 3 ≤ a) (D : DCutoff) (t : ℝ) :
    Direction (probeSize D t) (univ : Finset (Site a)) (probeAt D t a) := by
  have hp := probe_periodic a D t
  have h₀ : 0 ≤ probeSize D t := zero_le_one.trans (le_max_left ..)
  refine ⟨hp,fun x _ => C2_le _ h₀ (fun b hb y hy => ?_)⟩
  by_cases hx : reduce a x = 0
  · have hs := offset_periodic hp hx
    have ht := congrArg (fun ψ : Sm => (pa b ψ : E3 → ℝ) y) hs
    rw [pa_shiftSmooth,shiftSmooth_apply] at ht
    have hm : y - offset x ∈ cube 0 := by
      refine mem_cube.mpr fun i => ?_
      simpa [offset] using mem_cube.mp hy i
    have he : ∀ z ∈ cube (0:Volume.Grid), (probeAt D t a : E3 → ℝ) z =
        ((t • D.bump : Sm) : E3 → ℝ) z := by
      intro z hz
      refine probe_cell ha D t (x := euclid z) (fun i => ?_)
      have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
      have h₁ : |z i| ≤ 1/2 := by simpa using mem_cube.mp hz i
      change z i ∈ Set.Ico _ _
      exact ⟨by linarith [(abs_le.mp h₁).1],by linarith [(abs_le.mp h₁).2]⟩
    rw [← ht,pa_on_cube he b _ hm]
    exact (le_C2 _ hb hm).trans (le_max_right ..)
  · have ho : reduce a x ∉ project a central := by rwa [project_central,mem_singleton]
    have he : ∀ z ∈ cube x, (probeAt D t a : E3 → ℝ) z = ((0:Sm):E3 → ℝ) z :=
      fun _ hz => wrap_zero (probe_confined D t) ho hz
    rw [pa_on_cube he b _ hy,map_zero]
    exact (abs_zero.le.trans h₀)

lemma probe_reg (D : DCutoff) (t : ℝ) {κ : ℝ} (hk : 0 ≤ κ) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ X : Finset (Site a),
      reg κ X (probeAt D t a) ≤ probeReg D t κ :=
  wrap_cost hk (probe_confined D t) central_level

end
end ConformalPhi4.Flow.FC.UV
