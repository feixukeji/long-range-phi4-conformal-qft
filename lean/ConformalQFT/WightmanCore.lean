import ConformalQFT.WightmanDependence

/-! A common open region of configurations for all word lengths. Its
gaps may be arbitrarily short; only their directions are constrained. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped ComplexConjugate
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1100000
variable {n m : ℕ} {z : Points n} {w : Points m} {δ : ℝ}

abbrev pole := timeStep 1
def cone (δ : ℝ) := {u : TubePoint | ∃ s : ℝ, 0 < s ∧ ∃ v ∈ Metric.ball pole δ, u = s • v}
def directed (n : ℕ) (δ : ℝ) := {z : Points n | ∀ i j, i < j → z j-z i ∈ cone δ}
def core (n : ℕ) (δ : ℝ) := {z ∈ directed n δ | ∀ i, z i ∈ Metric.ball pole δ}

lemma cone_open (δ : ℝ) : IsOpen (cone δ) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨s,hs,v,hv,rfl⟩
  have h : Continuous (fun x : TubePoint => s⁻¹ • x) := by fun_prop
  filter_upwards [(h.tendsto (s • v)).eventually (Metric.isOpen_ball.mem_nhds
    (by rwa [inv_smul_smul₀ hs.ne'] : s⁻¹ • s • v ∈ Metric.ball pole δ))] with y hy
  exact ⟨s,hs,_,hy,(smul_inv_smul₀ hs.ne' y).symm⟩

lemma core_open (n : ℕ) (δ : ℝ) : IsOpen (core n δ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h : ∀ᶠ y in 𝓝 z, ∀ i j, i < j → y j-y i ∈ cone δ := by
    simp only [eventually_all]
    intro i j hij
    exact (((continuous_apply j).sub (continuous_apply i)).tendsto z).eventually
      ((cone_open δ).mem_nhds (hz.1 i j hij))
  exact h.and (eventually_all.mpr fun i => ((continuous_apply i).tendsto z).eventually
    (Metric.isOpen_ball.mem_nhds (hz.2 i)))

lemma cone_upper (h : Metric.ball pole δ ⊆ upper) : cone δ ⊆ upper := by
  rintro _ ⟨s,hs,v,hv,rfl⟩
  exact upper_smul (h hv) hs

lemma core_subset (h : Metric.ball pole δ ⊆ upper) : core n δ ⊆ buffer n 0 :=
  fun _ hz => in_buffer.mpr ⟨fun i => h (hz.2 i),fun i j hij => cone_upper h (hz.1 i j hij)⟩

lemma mirror_norm (a : TubePoint) : ‖mirror a‖ = ‖a‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [mirror,Complex.norm_conj]
    exact norm_le_pi_norm _ _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simpa only [mirror,Complex.norm_conj] using norm_le_pi_norm (mirror a) i

lemma mirror_sub (a b : TubePoint) : mirror (a-b) = mirror a-mirror b := by
  funext i; simp [mirror]

lemma mirror_pole : mirror pole = -pole := by
  funext i; fin_cases i <;> simp [mirror,pole,timeStep,wick]

lemma mirror_ball {a : TubePoint} (h : a ∈ Metric.ball pole δ) :
    -mirror a ∈ Metric.ball pole δ := by
  rw [Metric.mem_ball,dist_eq_norm,show -mirror a-pole = -mirror (a-pole) by
    rw [mirror_sub,mirror_pole]; abel,norm_neg,mirror_norm]
  exact mem_ball_iff_norm.mp h

lemma mirror_cone {a : TubePoint} (h : a ∈ cone δ) : -mirror a ∈ cone δ := by
  obtain ⟨s,hs,v,hv,rfl⟩ := h
  refine ⟨s,hs,_,mirror_ball hv,?_⟩
  funext i
  simp [mirror,Complex.real_smul]

lemma core_joined (hz : z ∈ core n δ) (hw : w ∈ core m δ) : joined z w ∈ directed (n+m) δ := by
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at h <;>
    simp only [joined,Fin.append_left,Fin.append_right]
  · rw [← neg_sub,← mirror_sub]
    exact mirror_cone (hz.1 _ _ (Fin.rev_lt_rev.mpr (by omega)))
  · rename_i i j
    have hh := convex_ball pole δ (hw.2 j) (mirror_ball (hz.2 i.rev))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    exact ⟨2,by norm_num,_,hh,by
      rw [smul_add,smul_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,one_smul,
        sub_eq_add_neg]⟩
  · omega
  · exact hw.1 _ _ (by omega)

lemma core_bound (hδ : δ ≤ 1) (hz : z ∈ core n δ) (i : Fin n) : ‖z i‖ ≤ ‖pole‖+1 := by
  have h := (mem_ball_iff_norm.mp (hz.2 i)).le.trans hδ
  linarith [norm_sub_norm_le (z i) pole]

lemma joined_bound (hδ : δ ≤ 1) (hz : z ∈ core n δ) (hw : w ∈ core m δ)
    (i : Fin (n+m)) : ‖joined z w i‖ ≤ ‖pole‖+1 := by
  cases i using Fin.addCases with
  | left i => rw [joined,Fin.append_left,mirror_norm]; exact core_bound hδ hz _
  | right i => rw [joined,Fin.append_right]; exact core_bound hδ hw _

lemma joined_nonzero (hz : z ∈ buffer n 0) (hw : w ∈ buffer m 0) (i : Fin (n+m)) :
    (joined z w i 0).im ≠ 0 := by
  cases i using Fin.addCases with
  | left i =>
    rw [joined,Fin.append_left,mirror,Complex.conj_im]
    exact neg_ne_zero.mpr (show 0 < (z i.rev 0).im from ((in_buffer.mp hz).1 i.rev).1).ne'
  | right i =>
    rw [joined,Fin.append_right]
    exact (show 0 < (w i 0).im from ((in_buffer.mp hw).1 i).1).ne'

end
end ConformalQFT.Spacetime.Projective
