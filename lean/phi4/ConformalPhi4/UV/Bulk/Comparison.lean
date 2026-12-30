import ConformalPhi4.UV.Bulk.EndData
import ConformalPhi4.UV.Bulk.LocalQ

/-! §8 引理 compare 的单聚合物结论。常数可以依赖 ε、L 和支集大小，
不要求趋零的速度。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Bilocal

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {δ : ℝ}

lemma precision (O : Orbit P ε) {b : ℝ} (hb : 0 ≤ b) (hd : 0 < δ) :
    ∃ d > (0:ℝ), weightCost O b * d ≤ δ := by
  have hn := weightCost_nn O hb
  have hp : 0 < weightCost O b + 1 := by positivity
  refine ⟨_,div_pos hd hp,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith

theorem input_comparison (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (he : P.A * ε ≤ 1) : QComparison O J := by
  obtain ⟨a,ha,ga⟩ := close_bound (g_close O)
  obtain ⟨c,_,mc⟩ := close_bound (m_close O)
  let b := max (max a c) (max P.A (N.U*(1+N.W)))
  have h₁ : a ≤ b := (le_max_left ..).trans (le_max_left ..)
  have h₂ : c ≤ b := (le_max_right ..).trans (le_max_left ..)
  have h₃ : P.A ≤ b := (le_max_left ..).trans (le_max_right ..)
  have h₄ : N.U*(1+N.W) ≤ b := (le_max_right ..).trans (le_max_right ..)
  have hb := P.Ap.le.trans h₃
  intro δ hδ
  obtain ⟨d,hd,hcost⟩ := precision O hb hδ
  filter_upwards [cov_pair hj hg h₄ (ha.trans h₁) hd,ga d hd,mc d hd] with k hc hg' hm X hx hn
  have hw : KernelPair b d (O.x k).w (O.x k).w := by
    intro p
    have hu := ((O.x k).w.norm_data_le p).trans ((O.adm k).kernels.trans h₃)
    exact ⟨hu,hu,by rw [sub_self,norm_zero]; exact mul_nonneg hb hd.le⟩
  have H : Data O (O.J k) J (O.x k).g (O.x k).m (O.x k).g (O.x k).m (O.x k).w (O.x k).w b d :=
    ⟨hg'.mono hd.le h₁,hm.mono hd.le h₂,hc,hw,Bulk.finite O k,Bulk.finite O k,
      O.coupling6 he k,O.coupling6 he k⟩
  exact (estimate_pair H hd.le hb hx hn).trans (ENNReal.ofReal_le_ofReal hcost)

lemma rewrite_out (O : Orbit P ε) (I K : O.S.rg.Shell) (k : ℕ) (X : Finset Blk)
    (he : I.D.cov.Cp = K.D.cov.C) :
    outgoing O I k X = weighted (X := X) P.L 1 (next O I k).g (next O I k).m
      K.D.cov.C (next O I k).w := by
  rw [← he]; rfl

theorem out_comparison (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (he : P.A * ε < 1) : OutComparison O J := by
  obtain ⟨hG,hM⟩ := next_close h hj hg
  obtain ⟨a,ha,ga⟩ := close_bound hG
  obtain ⟨c,_,mc⟩ := close_bound hM
  let b := max (max a c) (max (P.A+1) (N.U*(1+N.W)))
  have h₁ : a ≤ b := (le_max_left ..).trans (le_max_left ..)
  have h₂ : c ≤ b := (le_max_right ..).trans (le_max_left ..)
  have h₃ : P.A+1 ≤ b := (le_max_left ..).trans (le_max_right ..)
  have h₄ : N.U*(1+N.W) ≤ b := (le_max_right ..).trans (le_max_right ..)
  have hb := zero_le_one.trans (ha.trans h₁)
  intro δ hδ
  obtain ⟨d,hd,hcost⟩ := precision O hb hδ
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (cov_pair hj hg h₄ (ha.trans h₁) hd),
    ga d hd,mc d hd,next_kernel hj hg hd h₃,next_ref h hj hg he] with k hc hg' hm hw hr X hx hn
  have H : Data O (O.J (k+1)) J (next O (O.J k) k).g (next O (O.J k) k).m
      (next O J k).g (next O J k).m (next O (O.J k) k).w (next O J k).w b d :=
    ⟨hg'.mono hd.le h₁,hm.mono hd.le h₂,hc,hw,next_finite O (O.J k) k,next_finite O J k,next_in O he.le k,hr⟩
  rw [rewrite_out O _ (O.J (k+1)) k X (O.cp k),rewrite_out O J J k X (by rw [CovarianceData.cov,hj.same])]
  exact (estimate_pair H hd.le hb hx hn).trans (ENNReal.ofReal_le_ofReal hcost)

end Bilocal

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

theorem local_comparisons (ht : O.Ten) (h : Higher O) (h₂ : Second O)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) (he : P.A * ε < 1) (hr : O.S.gbar ≤ P.cL) :
    LocalComparisons O J :=
  ⟨Bilocal.input_comparison hj hg he.le,(log_comparison ht h h₂ hj hg).single hr he.le,
    Bilocal.out_comparison h₂ hj hg he⟩

end
end ConformalPhi4.Flow.FC.UV.Bulk

namespace ConformalPhi4.Flow.FC.UV
open BMS Coupling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}

/-- 所需的九阶、十阶估计已经包含在给定方案中。 -/
theorem polymerComparison (D : DCutoff) (t : ℝ → ℝ) (hp : ComparisonPlan P) :
    PolymerComparison D t P := by
  apply Bulk.polymer_of_local hp
  have hm : Tendsto (fun ε => P.A * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul P.A
  filter_upwards [higher hp,second hp,hm.eventually_lt_const (lt_min one_pos P.clp)]
    with ε h h₂ he O hg ht ha A hA
  have hε := lt_min_iff.mp he
  exact Bulk.local_comparisons ht (h O) (h₂ O) (reference_reindex ha hg A hA) hg hε.1
    (O.S.coupling_range.2.trans hε.2.le)

/-- LaplaceEstimates 的第一分量，保持原量词顺序。 -/
theorem polymerComparison_of_BMS (_H₉ : BMSEstimatesOrder 9) (_H₁₀ : BMSEstimatesOrder 10)
    {D : DCutoff} {t : ℝ → ℝ} (_hs : Shape D t) :
    ∀ {ρ : Mollifier R3} {N : NoiseBasis ρ}, Matched D t N →
      ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P → PolymerComparison D t P :=
  fun _ => Eventually.of_forall fun _ _ _ hp => polymerComparison D t hp

end ConformalPhi4.Flow.FC.UV
