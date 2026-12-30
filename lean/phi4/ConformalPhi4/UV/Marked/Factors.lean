import ConformalPhi4.UV.Marked.InnerTail
import ConformalPhi4.UV.Marked.OtherTail

/-! 先在有限窗内比较，再用两侧各自的标记尾界去掉窗口。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}
variable {n j r s d : ℕ} {u v : ℕ → Sm}
open BMS.Layers Polymer Extraction Ins
variable {B Y : Finset Blk}

lemma zero_mul_bounded {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝 0)) {K : ℝ} (hb : ∀ᶠ i in l, |b i| ≤ K) :
    Tendsto (fun i => a i * b i) l (𝓝 0) := by
  have ht := ha.abs.mul_const K
  rw [abs_zero,zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [ht.eventually_lt_const hd,hb] with i hi hu
  rw [Real.dist_eq,sub_zero,abs_mul]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_lt hi

lemma Pair.terms (h : Pair O A g μ) (H : Ready W w e) (room : Volume.TerminalRoom A)
    (hf : BoundedTest R M f) (r : ℕ) (hx : Layer X) :
    Tendsto (fun p => markedUnit H O f r p.1 X * liftedHole O p.1 p.2 X -
      otherUnit A g μ f r p.1 X * Volume.rInfinite A g μ p.1 X) depths (𝓝 0) := by
  have hu := h.units H hf r hx
  obtain ⟨a,ha,_⟩ := hu
  have ht := (ha.comp depths_fst).mul (h.holes H room hx)
  have hv := zero_mul_bounded ((h.units H hf r hx).gap.comp depths_fst)
    (b := fun p => Volume.rInfinite A g μ p.1 X) (K := 2^X.card)
    (Eventually.of_forall fun p => by
      obtain ⟨hp,hb,_⟩ := Volume.infinite_bounds room h.crit p.1 hx
      rwa [abs_of_pos hp])
  rw [mul_zero] at ht
  have hh := ht.add hv
  rw [zero_add] at hh
  exact hh.congr fun p => by simp only [Function.comp_apply]; ring

lemma Pair.sums (h : Pair O A g μ) (H : Ready W w e) (room : Volume.TerminalRoom A)
    (hf : BoundedTest R M f) (r s : ℕ) :
    Tendsto (fun p => innerSum H O f r s p.1 p.2 - refSum A g μ f r s p.1) depths (𝓝 0) := by
  simpa only [innerSum,refSum,sum_sub_distrib,sum_const_zero] using
    tendsto_finsetSum (blocks s).powerset (fun X hx => h.terms H room hf r
      (X := X) (fun x he => blocks_layer s x (mem_powerset.mp hx he)))

theorem Pair.factors (h : Pair O A g μ) (H : Ready W w e) (room : Volume.TerminalRoom A)
    (hs : P.starCost * e^(9/4:ℝ) ≤ 1)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) :
    Tendsto (fun p => innerFactor H O f p.1 p.2 - refFactor A g μ f r p.1) depths (𝓝 0) := by
  obtain ⟨J,hj,_⟩ := h.shell
  obtain ⟨b,hb⟩ := inner_tail H hj h.smooth hf hr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (b+initialCost A M r)
  rw [zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨d,hd'⟩ := (ht.eventually_lt_const (half_pos hd)).exists
  filter_upwards [hb d,Metric.tendsto_nhds.mp (h.sums H room hf r (r+2*d)) _
    (half_pos hd)] with p hp hv
  have hu := (reference_tail h room hs hf hr (d := d) (Nat.le_add_left _ r) p.1).2
  rw [abs_sub_comm] at hu
  rw [Real.dist_eq,sub_zero] at hv ⊢
  refine (abs_sub_le _ _ _).trans_lt ((add_le_add hp
    ((abs_sub_le _ _ _).trans (add_le_add hv.le hu))).trans_lt ?_)
  linarith only [hd']

end
end ConformalPhi4.Flow.FC.UV.Marked
