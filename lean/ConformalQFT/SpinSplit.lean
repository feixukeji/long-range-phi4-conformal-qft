import ConformalQFT.Griffiths
import ConformalQFT.PositiveIntegral

/-! Reflection through a layer of sites. Keep that layer fixed while integrating
the two open halves. The terms joining the halves give a positive kernel. -/
open MeasureTheory Set Filter Topology Finset
open scoped ComplexOrder ComplexConjugate
namespace ConformalQFT.Lattice
open Griffiths
noncomputable section
namespace SpinSplit
set_option maxHeartbeats 1400000

variable {C P : Type} {E : Finset Site}

abbrev Triple (C P : Type) := (C → ℝ) × (P → ℝ) × (P → ℝ)

def combine (e : C ⊕ (P ⊕ P) ≃ E) : Triple C P ≃ᵐ Space E :=
  ((MeasurableEquiv.refl (C → ℝ)).prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : P ⊕ P => ℝ)).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : C ⊕ (P ⊕ P) => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e))

lemma combine_preserves [Fintype C] [Fintype P] (e : C ⊕ (P ⊕ P) ≃ E) :
    MeasurePreserving (combine e) volume volume := by
  have h₁ : MeasurePreserving ((MeasurableEquiv.refl (C → ℝ)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : P ⊕ P => ℝ)).symm) volume volume :=
    (MeasurePreserving.id _).prod (volume_measurePreserving_sumPiEquivProdPi_symm _)
  exact ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm _)).comp h₁

variable (e : C ⊕ (P ⊕ P) ≃ E)

def mid (i : C) := e (.inl i)
def neg (i : P) := e (.inr (.inl i))
def pos (i : P) := e (.inr (.inr i))

lemma combine_apply (z : Triple C P) (i : C ⊕ (P ⊕ P)) :
    combine e z (e i) = Sum.elim z.1 (Sum.elim z.2.1 z.2.2) i := by
  unfold combine
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.trans_apply,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rcases i with i | (i|i) <;> rfl

@[simp] lemma combine_mid (z : Triple C P) (i : C) : combine e z (mid e i) = z.1 i :=
  combine_apply e z (.inl i)
@[simp] lemma combine_neg (z : Triple C P) (i : P) : combine e z (neg e i) = z.2.1 i :=
  combine_apply e z (.inr (.inl i))
@[simp] lemma combine_pos (z : Triple C P) (i : P) : combine e z (pos e i) = z.2.2 i :=
  combine_apply e z (.inr (.inr i))

variable [Fintype C] [Fintype P]

lemma sum_parts (f : E → ℝ) :
    ∑ i, f i = (∑ i, f (mid e i)) + ((∑ i, f (neg e i)) + ∑ i, f (pos e i)) := by
  rw [← e.sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

def wall (s g m : ℝ) (c : C → ℝ) :=
  ∑ i, ((∑ j, J s (mid e i) (mid e j) * c i * c j) + single s g m 0 (c i))

def half (s g m : ℝ) (c : C → ℝ) (x : P → ℝ) :=
  (wall e s g m c)/2 +
    (∑ i, ∑ j, J s (mid e i) (pos e j) * c i * x j) +
    ∑ i, ((∑ j, J s (pos e i) (mid e j) * x i * c j) +
      (∑ j, J s (pos e i) (pos e j) * x i * x j) + single s g m 0 (x i))

def cross (s : ℝ) (i j : P) := coupling s ((neg e i).val - (pos e j).val)

omit [Fintype C] in
lemma exchange (s : ℝ) (x y : P → ℝ) :
    (∑ i, ∑ j, J s (neg e i) (pos e j) * x i * y j) +
      (∑ i, ∑ j, J s (pos e i) (neg e j) * y i * x j) =
      ∑ i, ∑ j, x i * y j * cross e s i j := by
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : coupling s ((pos e j).val - (neg e i).val) =
      coupling s ((neg e i).val - (pos e j).val) := by
    rw [← coupling_even s ((pos e j).val - (neg e i).val), neg_sub]
  simp only [J,cross,he]
  ring

lemma weight_split (s g m : ℝ)
    (h₁ : ∀ i j, J s (mid e i) (neg e j) = J s (mid e i) (pos e j))
    (h₂ : ∀ i j, J s (neg e i) (mid e j) = J s (pos e i) (mid e j))
    (h₃ : ∀ i j, J s (neg e i) (neg e j) = J s (pos e i) (pos e j))
    (c : C → ℝ) (x y : P → ℝ) :
    logW s g m 0 (combine e (c,x,y)) =
      half e s g m c x + half e s g m c y + ∑ i, ∑ j, x i * y j * cross e s i j := by
  rw [← exchange e s x y,logW,sum_parts e]
  simp only [sum_parts e,h₁,h₂,h₃,combine_mid,combine_neg,combine_pos,
    half,wall,sum_add_distrib]
  ring

lemma positive (s g m : ℝ)
    (h₁ : ∀ i j, J s (mid e i) (neg e j) = J s (mid e i) (pos e j))
    (h₂ : ∀ i j, J s (neg e i) (mid e j) = J s (pos e i) (mid e j))
    (h₃ : ∀ i j, J s (neg e i) (neg e j) = J s (pos e i) (pos e j))
    (hs : ∀ i j, cross e s i j = cross e s j i)
    (hp : ∀ a : P → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * cross e s i j)
    (F : (P → ℝ) → ℂ) (hf : Continuous F) (c : C → ℝ) :
    0 ≤ ∫ z : (P → ℝ) × (P → ℝ),
      W s g m 0 (combine e (c,z)) • (conj (F z.1) * F z.2) := by
  let G (x : P → ℝ) := (Real.exp (half e s g m c x) : ℂ) * F x
  let K (z : (P → ℝ) × (P → ℝ)) := conj (G z.1) * G z.2 *
    (Real.exp (∑ i, ∑ j, z.1 i * z.2 j * cross e s i j) : ℂ)
  have hc : Continuous K := by
    have hG : Continuous G := by unfold G half single; fun_prop
    unfold K; fun_prop
  refine (PositiveIntegral.nonneg (μ := volume) K hc
    (PositiveIntegral.exp_kernel (cross e s) hs hp G)).trans_eq ?_
  rw [← Measure.volume_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun ⟨x,y⟩ => ?_)
  simp only [K,G,W,weight_split e s g m h₁ h₂ h₃,Real.exp_add,
    Complex.real_smul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

lemma integral (s g m : ℝ)
    (h₁ : ∀ i j, J s (mid e i) (neg e j) = J s (mid e i) (pos e j))
    (h₂ : ∀ i j, J s (neg e i) (mid e j) = J s (pos e i) (mid e j))
    (h₃ : ∀ i j, J s (neg e i) (neg e j) = J s (pos e i) (pos e j))
    (hs : ∀ i j, cross e s i j = cross e s j i)
    (hp : ∀ a : P → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * cross e s i j)
    (F : (P → ℝ) → ℂ) (hf : Continuous F) (U : Spin → ℂ) (hu : Measurable U)
    (he : ∀ z : Triple C P, U (replace E 0 (combine e z)) = conj (F z.2.1) * F z.2.2) :
    0 ≤ ∫ σ, U σ ∂finiteLaw s g m 0 E := by
  rw [finiteLaw,integral_map (replace_measurable E).aemeasurable hu.aestronglyMeasurable,
    free_density,integral_tilted]
  let I (t : Space E) := W s g m 0 t • U (replace E 0 t)
  have hi : 0 ≤ ∫ t, I t := by
    rw [← (combine_preserves e).integral_comp (combine e).measurableEmbedding I]
    let Z (z : Triple C P) := W s g m 0 (combine e z) • (conj (F z.2.1) * F z.2.2)
    have h : (fun z => I (combine e z)) = Z := funext fun z => by simp only [I,Z,he]
    rw [h]
    by_cases hz : Integrable Z
    · change 0 ≤ ∫ z, Z z ∂volume.prod volume
      rw [integral_prod Z hz]
      exact integral_nonneg fun c => positive e s g m h₁ h₂ h₃ hs hp F hf c
    · rw [integral_undef hz]
  have hz : 0 ≤ ∫ t : Space E, Real.exp (logW s g m 0 t) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  refine (smul_nonneg (inv_nonneg.mpr hz) hi).trans_eq ?_
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [I,W,smul_smul,div_eq_inv_mul]

end SpinSplit
end
end ConformalQFT.Lattice
