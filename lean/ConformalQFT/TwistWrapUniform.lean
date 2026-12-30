import ConformalQFT.MeshVariance
import ConformalQFT.ShellData

/-! Uniform control of the mesh translations for a varying Schwartz test.
Each derivative falls on the test. The variation bound for the prefix
then controls the difference from the fixed limiting test at every depth. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4
open scoped SchwartzMap FourierTransform Real ContDiff
open private next_direction discrete_direction shift_sum prefix_integrable
  from ConformalQFT.MeshVariance
noncomputable section
set_option maxHeartbeats 1600000

namespace Wrap
variable {f : ℕ → Test} {g : Test} {D : Set R3}

lemma tests (hf : Tendsto f atTop (𝓝 g)) :
    TendstoUniformly (fun i x => f i x) g atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [((schwartz_withSeminorms ℝ R3 ℝ).tendsto_nhds _ _).mp hf (0,0) δ hδ]
    with i hi x
  rw [dist_comm,dist_eq_norm]
  exact (SchwartzMap.norm_le_seminorm ℝ (f i - g) x).trans_lt hi

lemma support_limit (hf : Tendsto f atTop (𝓝 g)) (hd : IsCompact D)
    (he : ∀ i, tsupport (f i) ⊆ D) : tsupport g ⊆ D := by
  refine closure_minimal ?_ hd.isClosed
  intro x hx
  by_contra hout
  have hz (i) : f i x = 0 := image_eq_zero_of_notMem_tsupport fun h => hout (he i h)
  exact hx (tendsto_nhds_unique ((tests hf).tendsto_at x)
    (tendsto_const_nhds.congr fun i => (hz i).symm))

lemma test_jet {n : ℕ} (v : Fin n → R3) (hv : ∀ i, ‖v i‖ = 1) (f g : Test) (x : R3) :
    |diff n v f x - diff n v g x| ≤ SchwartzMap.seminorm ℝ 0 n (f-g) := by
  have he : iteratedFDeriv ℝ n (f-g : Test) x =
      iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x :=
    iteratedFDeriv_sub_apply (f.contDiffAt n) (g.contDiffAt n)
  have h := (iteratedFDeriv ℝ n (f-g : Test) x).le_opNorm v
  rw [show ∏ i, ‖v i‖ = 1 by simp [hv],mul_one] at h
  refine le_trans ?_ (h.trans (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _))
  rw [he,Real.norm_eq_abs]
  exact le_rfl

lemma zero_diff (v : Fin 0 → R3) (p : R3 → ℝ) : diff 0 v p = p := by
  funext x
  rw [diff,iteratedFDeriv_zero_apply]

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)} {s : ℝ} {L : ℕ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 < L)

include hB hF hn hs hl in
lemma smooth (k : ℕ) {p : R3 → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (shift F s L k p) := by
  rw [shift_sum hB hF hn hs hl]
  exact ContDiff.sum fun _ _ => contDiff_const.mul (hp.comp (contDiff_id.sub contDiff_const))

include hB hF hn hu hz hs hl in
lemma limit_smooth (hg : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun x => ∫ y, prefixLimit F u s y * g (x-y)) :=
  hg.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (prefix_integrable hB hF hn hu hz hs hl).locallyIntegrable (g.smooth ⊤)

include hB hF hn hs hl in
lemma commute (k : ℕ) {p : R3 → ℝ} (hp : ContDiff ℝ ∞ p)
    (n : ℕ) (v : Fin n → R3) : diff n v (shift F s L k p) = shift F s L k (diff n v p) := by
  induction n generalizing p with
  | zero => rw [zero_diff,zero_diff]
  | succ n ih =>
    let w := v (Fin.last n)
    let q (x : R3) := fderiv ℝ p x w
    have hq : ContDiff ℝ ∞ q := (hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have he : diff (n+1) v p = diff n (Fin.init v) q :=
      funext (next_direction v hp (fun _ => rfl))
    rw [he,← ih hq]
    refine funext (next_direction v (smooth hB hF hn hs hl k hp) fun x => ?_)
    rw [shift_sum hB hF hn hs hl k p,shift_sum hB hF hn hs hl k q]
    exact discrete_direction _ _ _ hp x w

include hB hF hn hs hl in
private lemma jet_bound :
    ∃ C > (0:ℝ), ∀ (k n : ℕ) (v : Fin n → R3), (∀ i, ‖v i‖ = 1) →
      ∀ (p q : Test) (x : R3),
        |diff n v (shift F s L k p) x - diff n v (shift F s L k q) x| ≤
          C * SchwartzMap.seminorm ℝ 0 n (p-q) := by
  obtain ⟨C,hC,h⟩ := prefix_variation hB hF hn
  refine ⟨C,hC,fun k n v hv p q x => ?_⟩
  let S := cube (L^k)
  let M := SchwartzMap.seminorm ℝ 0 n (p-q)
  have hM : 0 ≤ M := apply_nonneg _ _
  have hb : (∑ z ∈ S, |prefixCov F s L k z / ((L^k:ℕ):ℝ)^3|) ≤ C := by
    simp only [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ ((L^k:ℕ):ℝ)^3)]
    rw [← Finset.sum_div,div_eq_inv_mul,← inv_pow,Nat.cast_pow]
    exact h s hs L (by exact_mod_cast hl.le) k S
  rw [commute hB hF hn hs hl k (p.smooth ⊤),commute hB hF hn hs hl k (q.smooth ⊤),
    shift_sum hB hF hn hs hl k (diff n v p),shift_sum hB hF hn hs hl k (diff n v q)]
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hb hM))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (test_jet v hv p q _) (abs_nonneg _)

include hB hF hn hu hz hs hl in
theorem derivatives {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hf : Tendsto f atTop (𝓝 g)) (hg : HasCompactSupport g)
    (n : ℕ) (v : Fin n → R3) (hv : ∀ i, ‖v i‖ = 1) :
    TendstoUniformly (fun i => diff n v (shift F s L (k i) (f i)))
      (diff n v (fun x => ∫ y, prefixLimit F u s y * g (x-y))) atTop := by
  obtain ⟨C,hC,h⟩ := jet_bound hB hF hn hs hl
  have ht := shift_derivatives hB hF hn hu hz hs hl (g.smooth ⊤) hg n v
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [hk.eventually (Metric.tendstoUniformly_iff.mp ht _ (half_pos hδ)),
    ((schwartz_withSeminorms ℝ R3 ℝ).tendsto_nhds _ _).mp hf (0,n) (δ/2/C) (by positivity)]
    with i hi hi' x
  refine (dist_triangle _ (diff n v (shift F s L (k i) g) x) _).trans_lt ?_
  have hh : SchwartzMap.seminorm ℝ 0 n (f i-g) < δ/2/C := hi'
  have he := (h (k i) n v hv (f i) g x).trans_lt
    ((lt_div_iff₀' hC).mp hh)
  rw [← Real.dist_eq,dist_comm] at he
  exact (add_lt_add (hi x) he).trans_eq (add_halves _)

include hB hF hn hu hz hs hl in
lemma values {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hf : Tendsto f atTop (𝓝 g)) (hg : HasCompactSupport g) :
    TendstoUniformly (fun i => shift F s L (k i) (f i))
      (fun x => ∫ y, prefixLimit F u s y * g (x-y)) atTop := by
  simpa only [zero_diff] using
    derivatives hB hF hn hu hz hs hl hk hf hg 0 Fin.elim0 (fun i => Fin.elim0 i)

end Wrap
end
end ConformalQFT.Lattice.Mesh
