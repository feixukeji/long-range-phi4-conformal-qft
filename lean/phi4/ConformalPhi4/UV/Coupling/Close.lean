import ConformalPhi4.UV.Coupling.Read
import ConformalPhi4.UV.Bulk.Limit

/-! 紧集上的成对收敛。两列各自可以没有极限。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section

def Close {E : Type} [MetricSpace E] (x y : ℕ → E) :=
  (∃ K : Set E, IsCompact K ∧ ∀ k, x k ∈ K ∧ y k ∈ K) ∧
    Tendsto (fun k => dist (x k) (y k)) atTop (𝓝 0)

namespace Close
variable {E F : Type} [MetricSpace E] [MetricSpace F] {x y : ℕ → E} {u v : ℕ → F}

lemma pair (h : Close x y) (h' : Close u v) :
    Close (fun k => (x k,u k)) (fun k => (y k,v k)) := by
  obtain ⟨⟨K,hK,hx⟩,ht⟩ := h
  obtain ⟨⟨S,hS,hu⟩,ht'⟩ := h'
  refine ⟨⟨_,hK.prod hS,fun k => ⟨⟨(hx k).1,(hu k).1⟩,⟨(hx k).2,(hu k).2⟩⟩⟩,?_⟩
  simpa only [Prod.dist_eq,max_self] using ht.max ht'

lemma map (h : Close x y) {f : E → F} (hf : Continuous f) :
    Close (fun k => f (x k)) (fun k => f (y k)) := by
  obtain ⟨⟨K,hK,hx⟩,ht⟩ := h
  refine ⟨⟨_,hK.image hf,fun k => ⟨Set.mem_image_of_mem f (hx k).1,
    Set.mem_image_of_mem f (hx k).2⟩⟩,?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hd
  obtain ⟨r,hr,he⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) δ hd
  filter_upwards [ht.eventually_lt_const hr] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact he _ (hx k).1 _ (hx k).2 hk

lemma constant (x : E) : Close (fun _ => x) (fun _ => x) :=
  ⟨⟨_,isCompact_singleton (x := x),fun _ => ⟨rfl,rfl⟩⟩,by simp⟩

lemma of_bound {G : Type} [NormedAddCommGroup G] [ProperSpace G] {x y : ℕ → G} {B : ℝ}
    (h : ∀ k, ‖x k‖ ≤ B ∧ ‖y k‖ ≤ B) (ht : Tendsto (fun k => x k - y k) atTop (𝓝 0)) :
    Close x y := by
  refine ⟨⟨_,isCompact_closedBall 0 B,fun k => ?_⟩,?_⟩
  · simpa [mem_closedBall_zero_iff] using h k
  simp_rw [dist_eq_norm]
  exact tendsto_zero_iff_norm_tendsto_zero.mp ht

lemma same {G : Type} [NormedAddCommGroup G] [ProperSpace G] {x : ℕ → G} {B : ℝ}
    (h : ∀ k, ‖x k‖ ≤ B) : Close x x :=
  of_bound (fun k => ⟨h k,h k⟩) (by simp)

lemma diff {G : Type} [NormedAddCommGroup G] {x y : ℕ → G} (h : Close x y) :
    Tendsto (fun k => x k - y k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [dist_eq_norm] using h.2

lemma sum {ι : Type} (S : Finset ι) {f g : ι → ℕ → ℂ} (h : ∀ i ∈ S, Close (f i) (g i)) :
    Close (fun k => ∑ i ∈ S, f i k) (fun k => ∑ i ∈ S, g i k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using constant (0:ℂ)
  | insert i S hi ih =>
    have ha := (h i (mem_insert_self ..)).pair (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact ha.map (f := fun p => p.1+p.2) (by fun_prop)

end Close

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk}

theorem cp_close (h : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Close (fun k => (O.J k).D.cov.Cp 0) (fun _ => J.D.cov.Cp 0) := by
  refine Close.of_bound (B := N.K₁) (fun k => ?_) ?_
  · simp only [Real.norm_eq_abs]; exact ⟨(O.J k).cp_bound,J.cp_bound⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (Bulk.decay O (N.U * (1+N.W)))
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.norm_eq_abs]
  exact (h.covariance hg hk.ne').nCp _

theorem jet_close (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hx : IsPoly P.L 0 X) {j : ℕ} (hl : j < 9) :
    Close (fun k => readJet O (O.J k) k X j) (fun k => readJet O J k X j) :=
  Close.of_bound (fun k => ⟨read_bound O (O.J k) k hx hl.le,read_bound O J k hx hl.le⟩)
    (jet_limit h hj hg hx hl)

end
end ConformalPhi4.Flow.FC.UV.Coupling
