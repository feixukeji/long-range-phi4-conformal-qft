import ConformalQFT.KernelRPMonomial

/-! Reflection positivity for finite tensor interpolants, allowing different
numbers of variables in different summands. -/

open MeasureTheory ConformalPhi4
open scoped ComplexConjugate
namespace ConformalQFT.KernelRP
noncomputable section

variable {ν : Law} {S : Moments} {Δ : ℝ}

section Expansion
variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}

private lemma expansion (a : ι → ℂ) (b : κ → ℂ)
    (F : ι → Ω → ℂ) (G : κ → Ω → ℂ) (W : Ω → ℂ)
    (hi : ∀ i j, Integrable (fun x => conj (F i x) * G j x * W x) μ) :
    Integrable (fun x => conj (∑ i, a i * F i x) * (∑ j, b j * G j x) * W x) μ ∧
    (∫ x, conj (∑ i, a i * F i x) * (∑ j, b j * G j x) * W x ∂μ) =
      ∑ i, ∑ j, conj (a i) * b j * ∫ x, conj (F i x) * G j x * W x ∂μ := by
  let D (i : ι) (j : κ) (x : Ω) := conj (a i) * b j * (conj (F i x) * G j x * W x)
  have hd (i j) : Integrable (D i j) μ := (hi i j).const_mul _
  have he (x : Ω) : conj (∑ i, a i * F i x) * (∑ j, b j * G j x) * W x =
      ∑ i, ∑ j, D i j x := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold D; rw [map_mul]; ring
  simp_rw [he]
  have hs (i) : Integrable (fun x => ∑ j, D i j x) μ :=
    integrable_finsetSum _ fun j _ => hd i j
  refine ⟨integrable_finsetSum _ fun i _ => hs i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hs i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hd i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private lemma form_sum [IsProbabilityMeasure ν] (hi : IsScaleInvariantField Δ ν)
    (a : ι → ℂ) (b : κ → ℂ) (F : ι → Config → ℂ) (G : κ → Config → ℂ)
    (hf : ∀ i, MemLp (F i) 2 ν) (hg : ∀ j, MemLp (G j) 2 ν) :
    form ν timePlane.reflect (fun φ => ∑ i, a i * F i φ) (fun φ => ∑ j, b j * G j φ) =
      ∑ i, ∑ j, conj (a i) * b j * form ν timePlane.reflect (F i) (G j) := by
  have hint (i j) : Integrable (fun φ => conj (F i (timePlane.reflect φ)) * G j φ * 1) ν := by
    simp only [mul_one]
    exact ((hf i).comp_measurePreserving (timePlane.preserves hi)).star.integrable_mul (hg j)
  simpa only [form, mul_one] using
    (expansion a b (fun i φ => F i (timePlane.reflect φ)) G (fun _ => 1) hint).2

end Expansion

namespace Mesh
variable {r n m : ℕ} (M : Mesh r)

def observable (f : Kernel n) (φ : Config) : ℂ :=
  ∑ p, f (M.point p) * monomial (M.tests p) φ

lemma observable_memLp (hs : HasPointwiseCorrelations ν S) (f : Kernel n) :
    MemLp (M.observable f) 2 ν :=
  memLp_finsetSum _ fun p _ => (monomial_memLp hs (M.tests p)).const_mul _

lemma observable_local (f : Kernel n) :
    Measurable[localSigma timePlane.side] (M.observable f) := by
  let : MeasurableSpace Config := localSigma timePlane.side
  exact Finset.measurable_sum _ fun p _ => measurable_const.mul (monomial_local (M.tests p))

lemma observable_pair [IsProbabilityMeasure ν] (hi : IsScaleInvariantField Δ ν)
    (hs : HasPointwiseCorrelations ν S) (f : Kernel n) (g : Kernel m) :
    Integrable (integrand S (M.approx f) (M.approx g)) ∧
      form ν timePlane.reflect (M.observable f) (M.observable g) =
        ∫ z, integrand S (M.approx f) (M.approx g) z := by
  let a := fun p : Fin n → Fin M.size => f (M.point p)
  let b := fun q : Fin m → Fin M.size => g (M.point q)
  have h := expansion (μ := (volume : Measure (Tuples n × Tuples m))) a b
    (fun p z => ctensor (M.tests p) z.1) (fun q z => ctensor (M.tests q) z.2)
    (fun z => (S (n+m) (glue z) : ℂ))
    (fun p q => (monomial_pair hs (M.tests p) (M.tests q)).1)
  refine ⟨h.1, ?_⟩
  have hform := form_sum hi a b (fun p => monomial (M.tests p)) (fun q => monomial (M.tests q))
    (fun p => monomial_memLp hs _) (fun q => monomial_memLp hs _)
  refine hform.trans (Eq.trans ?_ h.2.symm)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [(monomial_pair hs (M.tests p) (M.tests q)).2]
  rfl

theorem positive [IsProbabilityMeasure ν] (hi : IsScaleInvariantField Δ ν)
    (hs : HasPointwiseCorrelations ν S) (hp : ReflectionPositive ν)
    (k : ℕ) (n : Fin k → ℕ) (f : ∀ i, Kernel (n i)) :
    let q := ∑ i, ∑ j, ∫ z, integrand S (M.approx (f i)) (M.approx (f j)) z
    q.im = 0 ∧ 0 ≤ q.re := by
  let F (i : Fin k) := M.observable (f i)
  have hf (i) : MemLp (F i) 2 ν := M.observable_memLp hs (f i)
  have hm : Measurable[localSigma timePlane.side] (fun φ => ∑ i, F i φ) := by
    let : MeasurableSpace Config := localSigma timePlane.side
    exact Finset.measurable_sum _ fun i _ => M.observable_local (f i)
  have h := hp timePlane (fun φ => ∑ i, F i φ) (memLp_finsetSum _ fun i _ => hf i)
    ⟨_, hm, Filter.EventuallyEq.rfl⟩
  have he := form_sum hi (fun _ => 1) (fun _ => 1) F F hf hf
  simp only [map_one, one_mul] at he
  simp_rw [he, F, fun i j => (M.observable_pair hi hs (f i) (f j)).2] at h
  exact h

end Mesh
end
end ConformalQFT.KernelRP
