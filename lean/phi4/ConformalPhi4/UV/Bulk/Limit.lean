import ConformalPhi4.UV.Bulk.Tail

/-! 只在有界聚合物大小上比较。误差不要求有幂次界，
抽取也只需原点读数的定性收敛。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS Tiling
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {O : Orbit P ε} {J : O.S.rg.Shell} {t : ℝ → ℝ}

namespace Bulk

def readouts (O : Orbit P ε) (J : O.S.rg.Shell) :=
  Tendsto (fun k => ((O.J k).eg (O.x k)).re - (J.eg (O.x k)).re) atTop (𝓝 0) ∧
  Tendsto (fun k => ((O.J k).em (O.x k)).re - (J.em (O.x k)).re) atTop (𝓝 0)

lemma decay (O : Orbit P ε) (C : ℝ) :
    Tendsto (fun k => C * O.S.rg.decay k) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt P.L1).comp
    (tendsto_atTop_mono (f := id) (g := fun k : ℕ => 2*k) (fun k => by dsimp; omega) tendsto_id)
  simpa only [mul_zero] using! h.inv_tendsto_atTop.const_mul C

lemma drift_term {K : ℝ} {v : ℕ → ℝ}
    (h : ∀ k : ℕ, k ≠ 0 → |v k| ≤ K * O.S.rg.decay k) :
    Tendsto (fun k => O.S.rg.q^2 * v k * O.gk k ^ 2) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (decay O (O.S.rg.q^2 * K * O.S.rg.gMax^2))
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hg : |O.gk k| ≤ O.S.rg.gMax := (O.S.rg.quartic_size O.S.scales.box
    (u := O.u k) ((O.crit.box k).trans (by norm_num))).2.2
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg O.S.rg.q),abs_of_nonneg (sq_nonneg (O.gk k))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h k hk.ne') (sq_nonneg _))
    (sq_le_sq.mpr (hg.trans (le_abs_self _))) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (h k hk.ne')))).trans_eq (by ring)

lemma step_limit (hr : readouts O J) (hu : localRem O J) (hs : SpareAt O)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Tendsto (fun k => O.S.rg.size (O.u (k+1) - J.flow.f (O.u k))) atTop (𝓝 0) := by
  obtain ⟨K,_,hb⟩ := hj.coefficients hg
  obtain ⟨B,_,hw⟩ := hj.kernel hg
  let v := fun k => (O.J k).flow.f (O.u k) - J.flow.f (O.u k)
  have hx : Tendsto (fun k => (v k).1) atTop (𝓝 0) := by
    have hh := hr.1.sub (drift_term (O := O)
      (v := fun k => (O.J k).av - J.av) (K := K) (fun k hk => (hb k hk).1))
    rw [sub_zero] at hh
    exact hh.congr fun k => (Step.coordinates (O.J k) J (O.u k)).1.symm
  have hy : Tendsto (fun k => (v k).2.1) atTop (𝓝 0) := by
    have hh := hr.2.sub (drift_term (O := O)
      (v := fun k => (O.J k).bv - J.bv) (K := K) (fun k hk => (hb k hk).2))
    rw [sub_zero] at hh
    exact hh.congr fun k => (Step.coordinates (O.J k) J (O.u k)).2.1.symm
  have hz : Tendsto (fun k => ‖(v k).2.2.1‖) atTop (𝓝 0) := hu.limit hs hj hg
  have hw' : Tendsto (fun k => ‖(v k).2.2.2‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg (v k).2.2.2) ?_ (decay O B)
    filter_upwards [eventually_gt_atTop 0] with k hk
    unfold v; rw [(Step.coordinates _ _ _).2.2]; exact hw k hk.ne'
  have hl := (hy.div_const O.S.rg.b).abs.max ((hx.div_const O.S.rg.a).abs.max
    ((hz.div_const O.S.rg.r).max (hw'.div_const O.S.rg.cw)))
  simpa only [zero_div,abs_zero,max_self] using! hl

end Bulk

def FiniteBulk (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, O.S.D.g = t ε • D.bump → O.Ten →
    ∀ (ht : 0 < t ε) (A : (bump D (t ε) ht).Dynamics P ε)
      (he : A.S.rg = O.S.rg), let J := Transport.shell he A.J
      Bulk.readouts O J ∧ Bulk.localRem O J

theorem FiniteBulk.tracks (hb : FiniteBulk D t P) (hp : ComparisonPlan P) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e), O.S.D.g = t e • D.bump →
      O.Ten ∧ ∀ (ht : 0 < t e) (A : (bump D (t e) ht).Dynamics P e) (g m : ℝ),
        A.Critical g m → Tracks O A g m := by
  filter_upwards [hb,hp.orbit,Bulk.spare hp] with e h hh hs O hg
  refine ⟨hh O,fun ht A g m hc => ?_⟩
  have he := same_rg (center_eq O.S ht hg) A
  have hJ := reference_reindex ht hg A he
  obtain ⟨hr,hu⟩ := h O hg (hh O) ht A he
  have hd := Bulk.step_limit hr hu (hs O) hJ hg
  have ha := track_path he hc
  exact ⟨he,nonauto_vanishing ((Transport.shell he A.J).autonomous_bounds hJ.budget)
    A.small P.large O.crit.box ha.1 ha.2 hd⟩

end
end ConformalPhi4.Flow.FC.UV
