import ConformalPhi4.UV.Coupling.Shell

/-! 对每个样本，耦合差在任意固定聚合物的方向范数中趋零。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section
set_option maxHeartbeats 1600000

lemma joint (D : CD) (φ : Sm) :
    Continuous (fun p : ℝ × E3 => Cov141.sm volume (D.ρ : E3 → ℝ) p.1 φ p.2) := by
  have hr := sm_cont D.ρ
  have hφ := sm_cont φ
  have he (p : ℝ × E3) : Cov141.sm volume D.ρ p.1 φ p.2 =
      ∫ y in Metric.closedBall (0:E3) (1/16), (D.ρ : E3 → ℝ) y * (φ : E3 → ℝ) (p.2-p.1 • y) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [mem_closedBall_zero_iff,not_le] at hy
    rw [D.ρs _ hy,zero_mul]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous (by fun_prop) (isCompact_closedBall _ _)

lemma on_cube (D : CD) (φ : Sm) (x : Blk) (a : MultiIndex) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ cube x.pos, |(pa a (smooth D s φ - φ) : E3 → ℝ) y| ≤ δ := by
  let F : C(ℝ × ↥(cube x.pos), ℝ) := ⟨fun p =>
    Cov141.sm volume D.ρ p.1 (pa a φ) (p.2 : E3), (joint D (pa a φ)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hh := (F.curry.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hh _ hδ] with s hs h y hy
  have hp : 0 < s := hs
  rw [dist_eq_norm] at h
  have hu := ((F.curry s-F.curry 0).norm_coe_le_norm ⟨y,hy⟩).trans h.le
  have hz : Cov141.sm volume D.ρ 0 (pa a φ) y = (pa a φ:E3 → ℝ) y := by
    simp only [Cov141.sm,zero_smul,sub_zero,integral_mul_const,D.ρ1,one_mul]
  rw [map_sub,smooth_pa D hp]
  change |(smooth D s (pa a φ) : E3 → ℝ) y - (pa a φ : E3 → ℝ) y| ≤ δ
  rw [smooth_apply D hp,← hz]
  exact hu

theorem direction (D : CD) (φ : Sm) (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) :
    Tendsto (fun s => directionNorm σ hσ X (restrictSmooth σ hσ X (smooth D s φ - φ)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ X, ∀ a ∈ mi 2, ∀ y ∈ cube x.pos,
      |(pa a (smooth D s φ - φ) : E3 → ℝ) y| ≤ δ/2 :=
    (eventually_all_finset X).mpr fun x _ =>
      (eventually_all_finset (mi 2)).mpr fun a _ => on_cube D φ x a (half_pos hδ)
  filter_upwards [hh] with s hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (apply_nonneg _ _)]
  refine lt_of_le_of_lt (directionNorm_restrict_le _ (half_pos hδ).le ?_) (half_lt_self hδ)
  exact fun x hx => C2_le _ (half_pos hδ).le fun a ha => hs x hx a (mem_mi.mpr ha)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

abbrev linked (O : Orbit P ε) (k : ℕ) := smooth O.S.D ((P.L:ℝ)^k)⁻¹

theorem linked_dir (O : Orbit P ε) (φ : Sm) (X : Finset Blk) :
    Tendsto (fun k => directionNorm O.S.rg.σ O.S.rg.hσ X
      (restrictSmooth O.S.rg.σ O.S.rg.hσ X (linked O k φ - φ))) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ => ((P.L:ℝ)^k)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_atTop_of_one_lt P.L1).inv_tendsto_atTop,
      Eventually.of_forall fun _ => inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) _)⟩
  exact (direction O.S.D φ _ _ X).comp hs

end
end ConformalPhi4.Flow.FC.UV.Coupling
