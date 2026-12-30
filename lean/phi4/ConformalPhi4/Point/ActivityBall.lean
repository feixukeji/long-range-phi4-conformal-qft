import ConformalPhi4.Point.GroupPacket

/-! 无限格上非平移不变的活动度小球。以下只对扰动求和，
不要求扰动本身支在一个共同根上。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m a b κ : ℝ} {A : D.Dynamics P ε} {u v : Data A} {y : Blk}
  {ι : Type} {s : Finset ι} {U : PairPlan P}

lemma large_add {i : ℕ} {p : ℝ} (hu : ∀ X, Regular (u X)) (hv : ∀ X, Regular (v X)) :
    large A i p κ (u+v) ≤ large A i p κ u + large A i p κ v := by
  unfold large globalFieldNorm
  refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
  intro X _
  obtain ⟨K,hK⟩ := hu X
  obtain ⟨J,hJ⟩ := hv X
  simp only [Pi.add_apply,← hK,← hJ]
  exact fieldNorm_add_le _ _ K J

lemma large_scale {i : ℕ} {p : ℝ} (hu : ∀ X, Regular (u X)) (z : ℂ) :
    large A i p κ (z • u) ≤ ENNReal.ofReal ‖z‖ * large A i p κ u := by
  unfold large globalFieldNorm
  rw [← polymerNorm_mul]
  refine polymerNorm_mono_poly fun X _ => ?_
  obtain ⟨K,hK⟩ := hu X
  rw [Pi.smul_apply,← hK]
  exact fieldNorm_smul_le _ _ z K

structure ActivityBall (A : D.Dynamics P ε) (i : ℕ) (p κ : ℝ) (u : Data A) (a : ℝ) : Prop where
  nn : 0 ≤ a
  support : SupportedOnPolymers P.L i u
  regular : ∀ X, Regular (u X)
  large_le : large A i p κ u ≤ ENNReal.ofReal a

namespace ActivityBall
variable {i : ℕ} {p : ℝ}

lemma mono (h : ActivityBall A i p κ u a) (hle : a ≤ b) : ActivityBall A i p κ u b :=
  ⟨h.nn.trans hle,h.support,h.regular,h.large_le.trans (ENNReal.ofReal_le_ofReal hle)⟩

lemma add (h : ActivityBall A i p κ u a) (h' : ActivityBall A i p κ v b) :
    ActivityBall A i p κ (u+v) (a+b) := by
  refine ⟨add_nonneg h.nn h'.nn,fun X hx φ => ?_,fun X => (h.regular X).add (h'.regular X),?_⟩
  · simp [h.support _ hx,h'.support _ hx]
  rw [ENNReal.ofReal_add h.nn h'.nn]
  exact (large_add h.regular h'.regular).trans (add_le_add h.large_le h'.large_le)

lemma smul (h : ActivityBall A i p κ u a) (z : ℂ) :
    ActivityBall A i p κ (z • u) (‖z‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nn,fun X hx φ => ?_,?_,?_⟩
  · simp [h.support _ hx]
  · intro X
    obtain ⟨K,hK⟩ := h.regular X
    exact ⟨K.smul z,by rw [Pi.smul_apply,← hK]; rfl⟩
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  exact (large_scale h.regular z).trans (mul_le_mul_of_nonneg_left h.large_le zero_le)

lemma null (A : D.Dynamics P ε) (i : ℕ) (p κ : ℝ) :
    ActivityBall A i p κ 0 0 :=
  ⟨le_rfl,fun _ _ _ => rfl,fun _ => Regular.const _,by
    rw [ENNReal.ofReal_zero]; exact (zeroPolymerNorms P.L i p _ _).1.le⟩

lemma sum {w : ι → Data A} {c : ι → ℝ} (h : ∀ j ∈ s, ActivityBall A i p κ (w j) (c j)) :
    ActivityBall A i p κ (∑ j ∈ s, w j) (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact null ..
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun _ h' => h _ (mem_insert_of_mem h'))

lemma anchored (v : A.V y) :
    ActivityBall A 0 0 (2*P.κ) v.val (Anchored.size v) := by
  have h := Anchored.spec v
  refine ⟨apply_nonneg _ _,h.support,h.regular,?_⟩
  rw [Anchored.size_eq]; exact large_double (Or.inl rfl)

lemma vector (hm : ModeReady P ε) (h : ActivityBall A 0 0 (2*P.κ) u a) :
    ∃ w : Family A, values w = u ∧ large A 0 0 (2*P.κ) (values w) ≠ ⊤ ∧
      Volume.star A 0 0 (values w) ≠ ⊤ := by
  let w : Family A := fun X => (h.regular X).choose
  have he : values w = u := funext fun X => (h.regular X).choose_spec
  have hl := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.large_le
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have ht := hm.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  refine ⟨w,he,?_⟩
  rw [he]
  exact ⟨hl,ne_top_of_le_ne_top hl (Initial.star_le_large A ht _ _)⟩

end ActivityBall
end
end ConformalPhi4.Volume
