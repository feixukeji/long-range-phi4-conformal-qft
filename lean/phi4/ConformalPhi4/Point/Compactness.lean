import ConformalPhi4.Point.Integrability

/-! 提取连续的点密度。先取逐点拓扑的聚点，再在可数稠密集上抽子列，
用等度连续性恢复构型空间上的逐点收敛。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC

theorem subsequence {X : Type} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ → X → ℝ} {B : X → ℝ} (he : Equicontinuous T)
    (hb : ∀ i x, |T i x| ≤ B x) :
    ∃ (S : X → ℝ) (p : ℕ → ℕ), Continuous S ∧ StrictMono p ∧
      (∀ x, |S x| ≤ B x) ∧ ∀ x, Tendsto (fun i => T (p i) x) atTop (𝓝 (S x)) := by
  have hc : IsCompact (Set.pi univ fun x => Icc (-(B x)) (B x)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨S,hS,hcl⟩ := hc.exists_mapClusterPt_of_frequently
    (f := T) (l := atTop) (Eventually.of_forall fun i x _ => abs_le.mp (hb i x)).frequently
  obtain ⟨u,_,hu⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hcs := hu.continuous_of_equicontinuous he
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense X
  let _ : Countable D := hD.to_subtype
  let r := fun g : X → ℝ => fun x : D => g x
  have hr : Continuous r := continuous_pi fun x => continuous_apply _
  obtain ⟨p,hp,hs⟩ := (hcl.continuousAt_comp hr.continuousAt).tendsto_subseq
  refine ⟨S,p,hcs,hp,fun x => abs_le.mpr (hS x (mem_univ _)),fun x => ?_⟩
  refine ((he.comp p) x).tendsto_of_mem_closure (s := D)
    hcs.continuousAt.continuousWithinAt (fun y hy => ?_) (hd x)
  exact (tendsto_pi_nhds.mp hs) ⟨y,hy⟩

variable {n : ℕ} {Δ C : ℝ}

def densityBound (hn : 2 ≤ n) (Δ C : ℝ) (x : Fin n → R3) :=
  C * ∏ i, neighborDistance hn x i ^ (-Δ)

lemma density_le (hn : 2 ≤ n) (hC : 0 ≤ C) {S : (Fin n → R3) → ℝ}
    (hb : ∀ x ∈ Conf (Fin n) R3, |S x| ≤ densityBound hn Δ C x)
    (f : Fin n → 𝓢(R3,ℝ)) :
    ∀ᵐ x, ‖(∏ i, f i (x i)) * S x‖ ≤ C * weighted Δ f x := by
  filter_upwards [ae_conf n] with x hx
  rw [Real.norm_eq_abs,abs_mul,weighted,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((hb _ hx).trans (mul_le_mul_of_nonneg_left
    (nearest_le_envelope hn x Δ) hC)) (abs_nonneg _)

lemma density_meas {S : (Fin n → R3) → ℝ} (hc : ContinuousOn S (Conf (Fin n) R3))
    (f : Fin n → 𝓢(R3,ℝ)) :
    AEStronglyMeasurable (fun x => (∏ i, f i (x i)) * S x) volume := by
  have h : AEStronglyMeasurable S volume := by
    have hm := hc.aestronglyMeasurable (μ := volume) isOpen_conf.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_conf n)] at hm
  exact (Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp
    (measurable_pi_apply i)).aestronglyMeasurable.mul h

lemma density_integrable (hn : 2 ≤ n) (hl : 0 < Δ) (hu : 2*Δ < 3) (hC : 0 ≤ C)
    {S : (Fin n → R3) → ℝ} (hc : ContinuousOn S (Conf (Fin n) R3))
    (hb : ∀ x ∈ Conf (Fin n) R3, |S x| ≤ densityBound hn Δ C x)
    (f : Fin n → 𝓢(R3,ℝ)) : Integrable fun x => (∏ i, f i (x i)) * S x :=
  ((weighted_integrable hl hu f).const_mul C).mono' (density_meas hc f) (density_le hn hC hb f)

theorem density_subsequence (hn : 2 ≤ n) (hl : 0 < Δ) (hu : 2*Δ < 3) (hC : 0 ≤ C)
    {T : ℕ → (Fin n → R3) → ℝ} (he : EquicontinuousOn T (Conf (Fin n) R3))
    (hb : ∀ i x, x ∈ Conf (Fin n) R3 → |T i x| ≤ densityBound hn Δ C x) :
    ∃ (S : (Fin n → R3) → ℝ) (p : ℕ → ℕ), ContinuousOn S (Conf (Fin n) R3) ∧
      StrictMono p ∧ (∀ x ∈ Conf (Fin n) R3, |S x| ≤ densityBound hn Δ C x) ∧
      ∀ f : Fin n → 𝓢(R3,ℝ), Tendsto (fun k => ∫ x, (∏ i, f i (x i)) * T (p k) x)
        atTop (𝓝 (∫ x, (∏ i, f i (x i)) * S x)) := by
  classical
  let U := Conf (Fin n) R3
  obtain ⟨A,p,hA,hp,ha,ht⟩ := subsequence
    (B := fun x : U => densityBound hn Δ C x) ((equicontinuous_restrict_iff T).mpr he)
    fun i x => hb i x x.property
  let S := fun x => if h : x ∈ U then A ⟨x,h⟩ else 0
  have hs (x) (h : x ∈ U) : S x = A ⟨x,h⟩ := dif_pos h
  have hc : ContinuousOn S U := by
    rw [continuousOn_iff_continuous_domRestrict,
      show U.domRestrict S = A by ext x; exact hs _ x.property]
    exact hA
  refine ⟨S,p,hc,hp,fun x hx => (hs _ hx).symm ▸ ha ⟨x,hx⟩,fun f => ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun x => C * weighted Δ f x)
    (fun k => density_meas (he.continuousOn (p k)) f)
    ((weighted_integrable hl hu f).const_mul C) (fun k => density_le hn hC (hb (p k)) f) ?_
  filter_upwards [ae_conf n] with x hx
  rw [hs _ hx]
  exact tendsto_const_nhds.mul (ht ⟨x,hx⟩)

end
end ConformalPhi4.Point
