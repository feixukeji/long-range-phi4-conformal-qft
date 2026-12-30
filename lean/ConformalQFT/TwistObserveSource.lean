import ConformalQFT.TwistObserveCompare
import ConformalQFT.PatchAverage

/-! Uniform bounds on the inputs of the marked comparison. Absolute
values in the Riemann sums give the total variation, also for sources
with cancellations and for the identically zero test. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Observe
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
  SpinCompact Ordinary
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option Elab.async false

variable {f : ℕ → Test} {f' : Test} {A : Set R3} {D : Finset Blk} {L : ℕ}
    {k : ℕ → ℕ}

lemma inside_box {a : ℕ → ℕ} (ht : Tendsto a atTop atTop)
    (hA : IsCompact A) (hA' : ∀ n, tsupport (f n) ⊆ A) :
    ∀ᶠ n in atTop, ∀ x, (a n:ℝ)/4 ≤ ‖x‖ → f n x = 0 := by
  obtain ⟨R,hR⟩ := hA.isBounded.exists_norm_le
  have hw : Tendsto (fun n => (a n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [hw.eventually (eventually_gt_atTop (4*R))] with n hn x hx
  exact image_eq_zero_of_notMem_tsupport fun h => by linarith [hR x (hA' n h)]

theorem atomic_bound (hl : 1 < L) (ht : Tendsto k atTop atTop)
    (hf : Tendsto f atTop (𝓝 f')) (hA : IsCompact A) (hA' : ∀ n, tsupport (f n) ⊆ A)
    (hD : ∀ x ∈ A, Located D x) :
    ∃ M ≥ (0:ℝ), ∀ᶠ n in atTop, Atomic D (pairing (L^(k n)) (f n)) M := by
  let H (n : ℕ) := L^(k n)
  have hH : Tendsto H atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hl).comp ht
  have hc : HasCompactSupport f' :=
    hA.of_isClosed_subset (isClosed_tsupport _) (Wrap.support_limit hf hA hA')
  have hsum : Tendsto (fun n => (∑' z : Site, |f n (point (H n) z)|) / (H n:ℝ)^3)
      atTop (𝓝 (∫ x, |f' x|)) := by
    refine moving_riemann hH f'.continuous.abs hc.abs
      (fun i z => |f i (point (H i) z)|) hA ?_ ?_
    · intro n z hz
      rw [image_eq_zero_of_notMem_tsupport (show point (H n) z ∉ tsupport (f n)
        from fun h => hz (hA' n h)),abs_zero]
    intro r hr z x hx
    have hw : TendstoUniformly (fun i t => f (r i) t) f' atTop :=
      fun d hd => hr.eventually (Wrap.tests hf d hd)
    exact (hw.tendsto_comp f'.continuous.continuousAt hx).abs
  let M := |(∫ x, |f' x|)| + 1
  have hm : (∫ x, |f' x|) < M := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨M,by unfold M; positivity,?_⟩
  filter_upwards [hsum.eventually (gt_mem_nhds hm),inside_box tendsto_id hA hA']
    with n hn hw
  exact pairing_atomic (pow_pos (zero_lt_one.trans hl) _) hw (fun x hx =>
    hD x (hA' n (subset_tsupport _ hx))) hn.le

theorem translation_bound {κ : ℝ} (hk : 0 < κ) {H : ℕ → Sm} {V : Sm}
    (ht : Tendsto (fun n => restrictSmooth 6 (by decide) D (H n)) atTop
      (𝓝 (restrictSmooth 6 (by decide) D V))) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, largeReg (2*κ) (restrictSmooth 6 (by decide) D (H n)) ≤ C := by
  let R := largeReg (2*κ) (restrictSmooth 6 (by decide) D V)
  have hR : 0 < R := Real.exp_pos _
  refine ⟨R+κ,add_pos hR hk,?_⟩
  have hh := ((large_continuous (X := D) (2*κ)).tendsto _).comp ht
  exact (hh.eventually (gt_mem_nhds (lt_add_of_pos_right R hk))).mono fun _ hn => hn.le

end
end ConformalQFT.Lattice.Mesh.Quotient.Observe
