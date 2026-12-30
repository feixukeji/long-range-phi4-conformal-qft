import ConformalQFT.SpinUniquenessOdd

/-! Equality of all even moments of a stationary Gibbs measure with
those of the plus state. -/

namespace ConformalQFT.Lattice.Uniqueness.Replica
open MeasureTheory Set Filter Topology Griffiths SpinTemper SpinCompact
noncomputable section
set_option maxHeartbeats 1700000
variable {s g m : ℝ} {D : Finset Site} {π ρ : State} {n : ℕ}

def term (x : Fin n → D) (S : Finset (Fin n)) (t : PairSpace D) :=
  (∏ j ∈ S, U (x j) t) * ∏ j ∈ Finset.univ \ S, V (x j) t

lemma term_cont (x : Fin n → D) (S : Finset (Fin n)) : Continuous (term x S) :=
  (continuous_finsetProd _ fun i _ => U_cont (x i)).mul
    (continuous_finsetProd _ fun i _ => V_cont (x i))

def productDiff (x : Fin n → D) (t : PairSpace D) :=
  (∏ i, t.1 (x i)) - ∏ i, t.2 (x i)

lemma product_expand (x : Fin n → D) (t : PairSpace D) :
    productDiff x t = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (1 - (-1:ℝ) ^ (Finset.univ \ S).card) * term x S t := by
  have ha (i : Fin n) : t.1 (x i) = U (x i) t + V (x i) t := by rw [U_eq,V_eq]; ring
  have hb (i : Fin n) : t.2 (x i) = U (x i) t + -V (x i) t := by rw [U_eq,V_eq]; ring
  simp only [productDiff,ha,hb,Finset.prod_add,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg]
  unfold term
  ring

lemma localized_product (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hr : Gibbs s g m ρ) (hi : AllInt ρ) (ht : ∀ a, MeasurePreserving (shift a) ρ ρ)
    (hn : Even n) (x : Fin n → D) (k : ℕ) :
    (∫ t, cutoff D k t * productDiff x t ∂joint D π ρ) = 0 := by
  have := hp.choose_spec.2.1
  have := hr.1
  let w (S : Finset (Fin n)) := 1 - (-1:ℝ) ^ (Finset.univ \ S).card
  let f (S : Finset (Fin n)) (t : PairSpace D) := w S * (cutoff D k t * term x S t)
  have hi' (S) : Integrable (f S) (joint D π ρ) :=
    (((cutoff_cont D k).mul (term_cont x S)).integrable_of_hasCompactSupport
      (cutoff_compact D k).mul_right).const_mul _
  have he (t) : cutoff D k t * productDiff x t =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S t := by
    rw [product_expand,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ fun S _ => hi' S]
  refine Finset.sum_eq_zero fun S hS => ?_
  unfold f w
  rw [integral_const_mul]
  rcases Nat.even_or_odd (Finset.univ \ S).card with heven|hodd
  · rw [heven.neg_one_pow,sub_self,zero_mul]
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS)
  rw [Finset.card_univ,Fintype.card_fin] at hcard
  have hodd' : Odd S.card := by
    obtain ⟨a,ha⟩ := hodd
    obtain ⟨b,hb⟩ := hn
    exact ⟨b-a-1,by omega⟩
  have hz := odd_zero hs hg hp hr hi ht x S (Finset.univ \ S) hodd' hodd
    (cutoff D k) (cutoff_cont D k) (cutoff_compact D k) (cutoff_inv D k)
    (fun t => (cutoff_mem D k t).1)
  exact mul_eq_zero_of_right _ hz

lemma project_moment (hi : AllInt π) (x : Fin n → D) :
    Integrable (fun t => ∏ i, t (x i)) (project D π) ∧
      (∫ t, ∏ i, t (x i) ∂project D π) = ∫ σ, ∏ i, σ (x i).val ∂π := by
  have hm : Continuous (fun t : Space D => ∏ i, t (x i)) :=
    continuous_finsetProd _ fun _ _ => continuous_apply _
  rw [project,integrable_map_measure hm.aestronglyMeasurable (proj_meas D).aemeasurable,
    integral_map (proj_meas D).aemeasurable hm.aestronglyMeasurable]
  exact ⟨hi _ (fun i => (x i).val),rfl⟩

theorem even_moment (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hr : Gibbs s g m ρ) (hi : AllInt ρ) (ht : ∀ a, MeasurePreserving (shift a) ρ ρ)
    (hn : Even n) (x : Fin n → Site) :
    (∫ σ, monomial x σ ∂π) = ∫ σ, monomial x σ ∂ρ := by
  have := hp.choose_spec.2.1
  have := hr.1
  let D := Finset.univ.image x
  let y (i : Fin n) : D := ⟨x i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨hL,eL⟩ := project_moment (plus_all (basic_range hs) hg hp) y
  obtain ⟨hR,eR⟩ := project_moment hi y
  have h1 := hL.comp_fst (project D ρ)
  have h2 := hR.comp_snd (project D π)
  have h3 : Integrable (productDiff y) (joint D π ρ) := h1.sub h2
  have hl := cutoff_integral h3
  simp_rw [localized_product hs hg hp hr hi ht hn y] at hl
  have hz : (∫ t, productDiff y t ∂joint D π ρ) = 0 :=
    tendsto_nhds_unique hl tendsto_const_nhds
  unfold productDiff joint at hz
  rw [integral_sub h1 h2, integral_fun_fst (fun t : Space D => ∏ i, t (y i)),
    integral_fun_snd (fun t : Space D => ∏ i, t (y i)),probReal_univ,probReal_univ,
    one_smul,one_smul,eL,eR] at hz
  exact sub_eq_zero.mp hz

lemma odd_moment (hf : MeasurePreserving Neg.neg π π) (hn : Odd n) (x : Fin n → Site) :
    (∫ σ, monomial x σ ∂π) = 0 := by
  have h := integral_map (μ := π) hf.measurable.aemeasurable
    (monomial_continuous x).aestronglyMeasurable
  have he (σ : Spin) : monomial x (-σ) = -monomial x σ := by
    simp only [monomial,Pi.neg_apply,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,
      hn.neg_one_pow,neg_one_mul]
  rw [hf.map_eq] at h
  simp only [he,integral_neg] at h
  linarith

end
end ConformalQFT.Lattice.Uniqueness.Replica
