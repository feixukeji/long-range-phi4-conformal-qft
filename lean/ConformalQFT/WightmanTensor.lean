import ConformalQFT.WightmanRayLimit

/-! Tensor products of real Schwartz tests as complex Schwartz kernels,
including the constant one on the zero-dimensional configuration space. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped SchwartzMap ContDiff
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

private lemma norm_le_prod (x : Sites n) : ‖x‖ ≤ ∏ i, (1+‖x i‖) := by
  refine (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))).mpr fun i => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod fun _ _ =>
      le_add_of_nonneg_right (norm_nonneg _)))

private lemma factor_bound (f : Test) (i : Fin n) (k l : ℕ) :
    ∃ C : ℝ, ∀ x : Sites n,
      (1+‖x i‖)^k * ‖iteratedFDeriv ℝ l (fun y : Sites n => f (y i)) x‖ ≤ C := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R3) i
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x => by
    simpa using! norm_le_pi_norm x i
  refine ⟨2^k * (Finset.Iic (k,l)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,fun x => ?_⟩
  have h := P.iteratedFDeriv_comp_right (f.smooth l) x (i := l) le_rfl
  change (1+‖x i‖)^k * ‖iteratedFDeriv ℝ l (f ∘ P) x‖ ≤ _
  rw [h]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,l)) le_rfl le_rfl f (x i))
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun _ _ => hP))

lemma tensor_decay (f : Tests n) (k l : ℕ) : ∃ C : ℝ, ∀ x : Sites n,
    ‖x‖^k * ‖iteratedFDeriv ℝ l (testProduct f) x‖ ≤ C := by
  let g (i : Fin n) (x : Sites n) := f i (x i)
  have hg (i : Fin n) : ContDiff ℝ l (g i) :=
    ((f i).smooth l).comp (contDiff_apply ℝ _ _)
  choose C hC using fun i j => factor_bound (f i) i k j
  refine ⟨∑ p ∈ (Finset.univ : Finset (Fin n)).sym l,
    ((p : Multiset (Fin n)).countPerms:ℝ) * ∏ i, C i ((p : Multiset (Fin n)).count i),fun x => ?_⟩
  have h := norm_iteratedFDeriv_prod_le (u := Finset.univ) (x := x) (n := l)
    (fun i _ => hg i) le_rfl
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_prod x) k) h
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← Finset.prod_pow,Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mul_left_comm,← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => by positivity)
    (fun i _ => hC i _ x)) (by positivity)

def realTensor (f : Tests n) : 𝓢(Sites n,ℝ) :=
  ⟨testProduct f,contDiff_prod (fun i _ => ((f i).smooth ⊤).comp (contDiff_apply ℝ _ _)),
    tensor_decay f⟩

def tensor (f : Tests n) : Kernel n :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (realTensor f)

lemma tensor_apply (f : Tests n) (x : Sites n) : tensor f x = ∏ i, (f i (x i) : ℂ) := by
  rw [← Complex.ofReal_prod]
  rfl

end
end ConformalQFT.Spacetime.Wick
