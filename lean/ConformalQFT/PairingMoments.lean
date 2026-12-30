import ConformalQFT.Definitions
import ConformalPhi4.Point.Distance

/-! Integrating the pairing formula on the configuration space. -/

open MeasureTheory ConformalPhi4

namespace ConformalQFT.Pairing
noncomputable section

/-- Extract slots `0` and `i.succ` and retain the order of the remaining slots. -/
private def splitPair {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+2) → R3) ≃ᵐ (Fin 2 → R3) × (Fin n → R3) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => R3) 0).trans <|
    ((MeasurableEquiv.refl R3).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => R3) i)).trans <|
    MeasurableEquiv.prodAssoc.symm.trans <|
    (MeasurableEquiv.piFinTwo (fun _ => R3)).symm.prodCongr (MeasurableEquiv.refl _)

private lemma splitPair_apply {n : ℕ} (i : Fin (n+1)) (x : Fin (n+2) → R3) :
    splitPair i x = (![x 0, x i.succ], fun j => x (i.succAbove j).succ) := by
  change ((MeasurableEquiv.piFinTwo (fun _ => R3)).symm
    (x 0, x ((0 : Fin (n+2)).succAbove i)),
    fun j => x ((0 : Fin (n+2)).succAbove (i.succAbove j))) = _
  simp only [Fin.zero_succAbove]
  apply Prod.ext _ rfl
  funext j
  fin_cases j <;> rfl

private lemma splitPair_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (splitPair i) volume (volume.prod volume) := by
  have h0 := volume_preserving_piFinSuccAbove (fun _ : Fin (n+2) => R3) 0
  have h1 := (MeasurePreserving.id (volume : Measure R3)).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => R3) i)
  have ha := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc : (R3 × R3) × (Fin n → R3) ≃ᵐ R3 × R3 × (Fin n → R3))
    volume_preserving_prodAssoc
  have h2 := (MeasurePreserving.symm _ (volume_preserving_piFinTwo (fun _ => R3))).prod
    (MeasurePreserving.id (volume : Measure (Fin n → R3)))
  exact h2.comp (ha.comp (h1.comp h0))

private def smeared (S : Moments) (f : Test) (n : ℕ) (x : Fin n → R3) :=
  (∏ i, f (x i)) * S n x

variable {ν : Law} {S : Moments}

private lemma moment (hs : HasPointwiseCorrelations ν S) (f : Test) (n : ℕ) :
    ∫ φ, φ f ^ n ∂ν = ∫ x, smeared S f n x := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smeared]
    using hs.moment n (fun _ => f)

lemma centered (hs : HasPointwiseCorrelations ν S) (h : ∀ x, S 1 x = 0) (f : Test) :
    ∫ φ, φ f ∂ν = 0 := by
  simpa [smeared, h] using moment hs f 1

/-- The recursion holds almost everywhere, so diagonal values cannot affect the
integral. Each term factors into a second moment and the remaining moment. -/
lemma recurrence (hs : HasPointwiseCorrelations ν S) (f : Test) (n : ℕ)
    (h : ∀ x : Fin (n+2) → R3, x ∈ Conf (Fin (n+2)) R3 →
      S (n+2) x = ∑ i : Fin (n+1), S 2 ![x 0, x i.succ] *
        S n (fun j => x (i.succAbove j).succ)) :
    ∫ φ, φ f ^ (n+2) ∂ν = ((n : ℝ)+1) * (∫ φ, φ f ^ 2 ∂ν) * ∫ φ, φ f ^ n ∂ν := by
  let G (z : (Fin 2 → R3) × (Fin n → R3)) := smeared S f 2 z.1 * smeared S f n z.2
  have hg : Integrable G (volume.prod volume) :=
    (hs.integrable 2 (fun _ => f)).mul_prod (hs.integrable n (fun _ => f))
  have hi (i : Fin (n+1)) : Integrable (fun x => G (splitPair i x)) :=
    (splitPair_preserving i).integrable_comp_of_integrable hg
  have he : smeared S f (n+2) =ᵐ[volume] fun x => ∑ i, G (splitPair i x) := by
    filter_upwards [Point.ae_conf (n+2)] with x hx
    change (∏ j, f (x j)) * S (n+2) x = _
    rw [h x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [splitPair_apply, Fin.prod_univ_succ, Fin.prod_univ_succAbove _ i]
    simp only [G, smeared, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [moment hs, moment hs, moment hs, integral_congr_ae he,
    integral_finsetSum _ (fun i _ => hi i)]
  have hG : ∫ z, G z ∂volume.prod volume =
      (∫ x, smeared S f 2 x) * ∫ x, smeared S f n x :=
    integral_prod_mul _ _
  simp_rw [fun i => (splitPair_preserving i).integral_comp' G, hG]
  simp [mul_assoc]

end
end ConformalQFT.Pairing
