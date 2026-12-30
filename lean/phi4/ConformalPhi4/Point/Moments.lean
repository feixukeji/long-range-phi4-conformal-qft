import ConformalPhi4.Point.Exponential
import ConformalPhi4.WardLimit

/-! 用正负两种源同时控制所有紧支逼近的乘积。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Limit
open Abstract (HasExp)
variable {ν : Law} {Δ : ℝ} {n : ℕ}

theorem prod_exp_dom [IsProbabilityMeasure ν] (hd : 0 ≤ Δ) (hs : DScale Δ ν)
    (he : HasExp ν) (hb : LapBound ν) (f : Fin n → Test) (u : Test) :
    Dominated ν (fun j φ => (∏ i, φ (trunc j (f i))) * Real.exp (φ (trunc j u))) := by
  induction n generalizing u with
  | zero =>
    simpa only [Finset.univ_eq_empty,Finset.prod_empty,one_mul] using
      exponential_dom hd hs he hb u
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    obtain ⟨V,hV,hv⟩ := ih g (u + f 0)
    obtain ⟨W,hW,hw⟩ := ih g (u - f 0)
    refine ⟨_,hV.add hW,?_⟩
    filter_upwards [hv,hw] with φ h₁ h₂
    intro j
    refine le_trans ?_ (add_le_add (h₁ j) (h₂ j))
    have ha : trunc j (u + f 0) = trunc j u + trunc j (f 0) := by
      ext x; simp [trunc_apply,mul_add]
    have hb' : trunc j (u - f 0) = trunc j u - trunc j (f 0) := by
      ext x; simp [trunc_apply,mul_sub]
    rw [Fin.prod_univ_succ,ha,hb',map_add,map_sub,sub_eq_add_neg]
    simp only [abs_mul,Real.abs_exp,Real.exp_add]
    let a := φ (trunc j (f 0))
    let b := φ (trunc j u)
    let c := ∏ i, φ (trunc j (g i))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ExpWard.abs_le_exp_add_exp a) (abs_nonneg c)) (Real.exp_pos b).le).trans_eq (by ring)

theorem prod_dom [IsProbabilityMeasure ν] (hd : 0 ≤ Δ) (hs : DScale Δ ν) (he : HasExp ν)
    (hb : LapBound ν) (f : Fin n → Test) :
    Dominated ν (fun j φ => ∏ i, φ (trunc j (f i))) := by
  have hz (j) : trunc j 0 = 0 := by ext x; simp [trunc_apply]
  simpa only [hz,map_zero,Real.exp_zero,mul_one] using prod_exp_dom hd hs he hb f 0

theorem prod_moments [IsProbabilityMeasure ν] (hd : 0 ≤ Δ) (hs : DScale Δ ν)
    (he : HasExp ν) (hb : LapBound ν) (f : Fin n → Test) :
    Integrable (fun φ => ∏ i, φ (f i)) ν ∧
    Tendsto (fun j => ∫ φ, ∏ i, φ (trunc j (f i)) ∂ν) atTop
      (𝓝 (∫ φ, ∏ i, φ (f i) ∂ν)) := by
  obtain ⟨V,hV,h⟩ := prod_dom hd hs he hb f
  have ht (φ : Field R3) : Tendsto (fun j => ∏ i, φ (trunc j (f i))) atTop
      (𝓝 (∏ i, φ (f i))) := tendsto_finsetProd _ fun i _ => trunc_field (f i) φ
  have hm (g : Fin n → Test) : Measurable (fun φ : Field R3 => ∏ i, φ (g i)) :=
    Finset.measurable_prod _ fun i _ => (FieldBorel.cont_ev (g i)).measurable
  constructor
  · refine hV.mono' (hm f).aestronglyMeasurable ?_
    filter_upwards [h] with φ hφ
    exact le_of_tendsto (ht φ).norm (Eventually.of_forall hφ)
  exact tendsto_integral_of_dominated_convergence V
    (fun j => (hm (fun i => trunc j (f i))).aestronglyMeasurable)
    hV (fun j => h.mono fun _ hφ => hφ j) (ae_of_all _ ht)

end
end ConformalPhi4.Point
