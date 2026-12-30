/-
`𝓢(E, ℝ)`（`E` 有限维）可分。对每个 `m`、`ε` 找可数集，使每个 `f` 在前 `m` 个半范数下可用其中的元素
逼近到 `ε`：在半范数有界的集合上，前 `m` 个半范数由有界闭球上的一致收敛控制，而 `C(闭球, F)` 可分。
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Topology
open scoped SchwartzMap

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace SchwartzSep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

instance finDimCMM (n : ℕ) : FiniteDimensional ℝ (E [×n]→L[ℝ] ℝ) :=
  FiniteDimensional.of_injective ({ toFun := ContinuousMultilinearMap.toMultilinearMap
                                    map_add' := fun _ _ => rfl
                                    map_smul' := fun _ _ => rfl } :
    (E [×n]→L[ℝ] ℝ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => E) ℝ) fun _ _ h =>
    ContinuousMultilinearMap.toMultilinearMap_injective h

instance scCMM (n : ℕ) : SecondCountableTopology (E [×n]→L[ℝ] ℝ) :=
  have := FiniteDimensional.proper ℝ (E [×n]→L[ℝ] ℝ)
  inferInstance

/-- 前 `m` 个半范数的上确界。 -/
noncomputable def P (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) : Seminorm ℝ 𝓢(E, ℝ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).sup (schwartzSeminormFamily ℝ E ℝ)

lemma P_le {m : ℕ} {f : 𝓢(E, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ≤ m, ∀ n ≤ m, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C) : P E m f ≤ C := by
  refine Seminorm.finset_sup_apply_le hC fun q hq => ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
  exact SchwartzMap.seminorm_le_bound ℝ q.1 q.2 f hC fun x => h q.1 (by omega) q.2 (by omega) x

lemma le_P {m k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (f : 𝓢(E, ℝ)) (x : E) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ P E m f := by
  refine (SchwartzMap.le_seminorm ℝ k n f x).trans ?_
  have h1 : schwartzSeminormFamily ℝ E ℝ (k, n) ≤ P E m :=
    Finset.le_sup (f := schwartzSeminormFamily ℝ E ℝ)
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
  exact h1 f

lemma P_mono {m m' : ℕ} (h : m ≤ m') (f : 𝓢(E, ℝ)) : P E m f ≤ P E m' f :=
  P_le (apply_nonneg _ _) fun _ hk _ hn x => le_P (hk.trans h) (hn.trans h) f x

/-- 限制到闭球的各阶导数。 -/
noncomputable def TR (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (R : ℝ) (f : 𝓢(E, ℝ)) :
    (n : Fin (m + 1)) → C(Metric.closedBall (0 : E) R, E [×n]→L[ℝ] ℝ) := fun n =>
  ⟨fun x => iteratedFDeriv ℝ n f x,
    ((f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_subtype_val⟩

lemma approx (m N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ D : Set 𝓢(E, ℝ), D.Countable ∧
    ∀ f : 𝓢(E, ℝ), P E (m + 1) f ≤ N → ∃ d ∈ D, P E m (f - d) ≤ ε := by
  have := FiniteDimensional.proper ℝ E
  set R : ℝ := 2 * N / ε + 1 with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ 2 * (N : ℝ) / ε := by positivity
                         linarith
  have hR0 : 0 < R := by linarith
  have : CompactSpace (Metric.closedBall (0 : E) R) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set B : Set 𝓢(E, ℝ) := {f | P E (m + 1) f ≤ N} with hB
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (TR E m R '' B)
  have hch : ∀ s : TR E m R '' B, ∃ d ∈ B, TR E m R d = s := fun s => s.2
  choose φ hφB hφ using hch
  refine ⟨φ '' S, hSc.image φ, fun f hf => ?_⟩
  set δ : ℝ := ε / R ^ m with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨s, hsS, hs⟩ := hSd.exists_dist_lt (⟨TR E m R f, f, hf, rfl⟩ : TR E m R '' B) hδ0
  refine ⟨φ s, ⟨s, hsS, rfl⟩, P_le hε.le fun k hk n hn x => ?_⟩
  have hsub : iteratedFDeriv ℝ n (f - φ s : 𝓢(E, ℝ)) x = iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n (φ s) x := by
    have h1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (x := x) (f.contDiffAt n) ((φ s).contDiffAt n)
    exact h1
  by_cases hx : ‖x‖ ≤ R
  · have h1 : ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n (φ s) x‖ ≤ δ := by
      have h2 : dist (TR E m R f) (TR E m R (φ s)) < δ := by rw [hφ s]; exact hs
      have h3 := (dist_le_pi_dist (TR E m R f) (TR E m R (φ s)) ⟨n, by omega⟩).trans h2.le
      have h4 := (ContinuousMap.dist_apply_le_dist (⟨x, by simpa using hx⟩ : Metric.closedBall (0 : E) R)).trans h3
      rwa [dist_eq_norm] at h4
    rw [hsub]
    calc ‖x‖ ^ k * _ ≤ R ^ m * δ := mul_le_mul ((pow_le_pow_left₀ (norm_nonneg x) hx k).trans
          (pow_le_pow_right₀ hR1 hk)) h1 (norm_nonneg _) (by positivity)
      _ = ε := by rw [hδ]; field_simp
  · rw [not_le] at hx
    have h1 := le_P (m := m + 1) (k := k + 1) (n := n) (by omega) (by omega) (f - φ s) x
    have h2 : P E (m + 1) (f - φ s) ≤ N + N := (map_sub_le_add _ _ _).trans (add_le_add hf (hφB s))
    have h3 : R * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f - φ s : 𝓢(E, ℝ)) x‖) ≤ 2 * N := by
      refine le_trans ?_ (h1.trans (h2.trans (le_of_eq (by ring))))
      rw [pow_succ, mul_comm (‖x‖ ^ k) ‖x‖, mul_assoc]
      exact mul_le_mul_of_nonneg_right hx.le (by positivity)
    have h4 : 2 * (N : ℝ) ≤ R * ε := by
      rw [hR, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
    exact le_of_mul_le_mul_left (h3.trans h4) hR0

/-- **`𝓢(E, ℝ)` 有可数稠密集**，写成半范数的形式。 -/
theorem exists_dense : ∃ D : Set 𝓢(E, ℝ), D.Countable ∧
    ∀ (m : ℕ) (f : 𝓢(E, ℝ)) (ε : ℝ), 0 < ε → ∃ d ∈ D, P E m (f - d) ≤ ε := by
  choose D hDc hD using fun q : ℕ × ℕ × ℕ => approx (E := E) q.1 q.2.1 (ε := 1 / ((q.2.2 : ℝ) + 1)) (by positivity)
  refine ⟨⋃ q, D q, countable_iUnion hDc, fun m f ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (P E (m + 1) f)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨d, hd, h⟩ := hD (m, N, j) f hN
  exact ⟨d, mem_iUnion.2 ⟨_, hd⟩, h.trans hj.le⟩

end SchwartzSep

end ConformalPhi4
