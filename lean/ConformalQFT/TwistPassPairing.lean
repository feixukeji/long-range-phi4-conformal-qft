import ConformalQFT.TwistPassLocal

/-! Moving mesh sources. The common compact support controls both
the Riemann sums and the total variation of the atomic functionals. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800

lemma Loc.eval {φ : ℕ → Sm} {ψ : Sm} (h : Loc φ ψ) {y : ℕ → R3} {x : R3}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => DCutoff.eval (φ n) (y n)) atTop (𝓝 (DCutoff.eval ψ x)) := by
  obtain ⟨X,_,hX⟩ := Wrap.cover (R := ‖x‖) (by decide : 1 < 3)
  obtain ⟨D,hD,hb⟩ := trace_bound_uniform (X := X) (hσ := by decide) (by decide : 4 ≤ 6)
  have hv : Continuous (DCutoff.eval ψ) := (sm_cont ψ).comp (PiLp.continuous_ofLp _ _)
  refine ((hv.tendsto _).comp hy).congr_dist (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) (g := fun n => D * ‖restrict X (φ n) - restrict X ψ‖) ?_ ?_)
  · filter_upwards [hy.norm.eventually_le_const (lt_add_one _)] with n hn
    obtain ⟨b,hb',hy'⟩ := hX _ hn
    let i : X := ⟨b,hb'⟩
    have ht := trace_le_direction (restrictSmooth 6 (by decide) X (φ n - ψ)) i (zeroIndex 2) hy'
    rw [trace_restrictSmooth _ i _ hy',show (zeroIndex 2).val = 0 from rfl,pa_zero] at ht
    rw [Function.comp_apply,dist_comm,Real.dist_eq,restrict,← map_sub]
    exact ht.trans (hb _)
  simpa only [sub_self,norm_zero,mul_zero] using ((h X).sub_const (restrict X ψ)).norm.const_mul D

variable {H : ℕ → ℕ} {f : ℕ → Test} {g : Test} {A : Set R3} {D : Finset Blk}
  (ht : Tendsto H atTop atTop) (hf : Tendsto f atTop (𝓝 g)) (hA : IsCompact A)
  (hs : ∀ n, tsupport (f n) ⊆ A)

include ht hf hA hs in
lemma pairing_moves : Moves (fun n => pairing (H n) (f n))
    (FluctuationLaw.smearSource (g ∘ DCutoff.euclid)) := by
  intro r hr φ ψ hφ
  have hg : HasCompactSupport g := hA.of_isClosed_subset (isClosed_tsupport _)
    (Wrap.support_limit hf hA hs)
  have hv : Continuous (DCutoff.eval ψ) := (sm_cont ψ).comp (PiLp.continuous_ofLp _ _)
  have he : FluctuationLaw.smearSource (g ∘ DCutoff.euclid) ψ =
      ∫ x, g x * DCutoff.eval ψ x :=
    (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding (fun x => g x * DCutoff.eval ψ x)
  rw [he]
  refine moving_riemann (H := H ∘ r) (ht.comp hr) (g.continuous.mul hv) hg.mul_right
    (fun i z => f (r i) (point (H (r i)) z) * DCutoff.eval (φ i) (point (H (r i)) z))
    hA ?_ ?_
  · intro i z hout
    rw [image_eq_zero_of_notMem_tsupport (show point (H (r i)) z ∉ tsupport (f (r i))
      from fun h => hout (hs _ h)),zero_mul]
  intro j hj z x hx
  have hu := Wrap.tests (hf.comp (hr.comp hj))
  exact (hu.tendsto_comp g.continuous.continuousAt hx).mul ((hφ.comp hj).eval hx)

include ht hf hA hs in
lemma pairing_atoms (ho : ∀ i, 0 < H i) (hd : ∀ x ∈ A, Located D x) :
    ∃ M, ∀ᶠ i in atTop, Atomic D (pairing (H i) (f i)) M := by
  have hg : HasCompactSupport g := hA.of_isClosed_subset (isClosed_tsupport _)
    (Wrap.support_limit hf hA hs)
  have hm : Tendsto (fun i => (∑' z : Site, |f i (point (H i) z)|) / (H i:ℝ)^3) atTop
      (𝓝 (∫ x, |g x|)) := by
    refine moving_riemann ht g.continuous.abs hg.abs (fun i z => |f i (point (H i) z)|) hA ?_ ?_
    · intro i z hout
      rw [image_eq_zero_of_notMem_tsupport (show point (H i) z ∉ tsupport (f i)
        from fun h => hout (hs _ h)),abs_zero]
    intro j hj z x hx
    exact ((Wrap.tests (hf.comp hj)).tendsto_comp g.continuous.continuousAt hx).abs
  obtain ⟨R,hR⟩ := hA.isBounded.exists_norm_le
  obtain ⟨a,ha⟩ := exists_nat_gt (4*R)
  refine ⟨(∫ x, |g x|)+1,?_⟩
  filter_upwards [hm.eventually_le_const (lt_add_one _)] with i hi
  refine pairing_atomic (a := a) (ho i) (fun x hx => image_eq_zero_of_notMem_tsupport ?_)
    (fun x hx => hd x (hs i (subset_tsupport _ hx))) hi
  intro h
  linarith [hR x (hs i h)]

lemma source_moves {L : ℕ} (ho : Odd L) (ε : ℝ) {j : ℕ → Sm → ℝ} {j' : Sm → ℝ}
    (hj : Moves j j') (i : ℕ) :
    Moves (fun n => source L ε (j n) i) (source L ε j' i) := by
  induction i with
  | zero => exact hj
  | succ i ih => exact fun r hr _ _ hφ => ih r hr (hφ.down ho ε)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
