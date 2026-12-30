import ConformalQFT.MeshRegular
import ConformalQFT.MeshWeights
import ConformalQFT.MeshContourGlobal
import ConformalPhi4.BMS.Stability

/-! Mesh averages of the single-block envelope. A covered subset of
fine blocks is estimated using the entire parent block; the energy
term in the envelope always uses continuous volume. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Stability QEstimate
open private up_index from ConformalQFT.MeshChildren
noncomputable section
set_option maxHeartbeats 1200000

lemma jets_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Seminorm ℝ E} {φ : E} {h : ℝ} {n : ℕ} {f : ι → E → ℂ} {a : ι → ℝ}
    (S : Finset ι) (hf : ∀ i ∈ S, Jets p φ h n (a i) (f i)) :
    Jets p φ h n (∑ i ∈ S, a i) (fun ψ => ∑ i ∈ S, f i ψ) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Jets.const _ (by simp)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {σ M L n : ℕ} {hσ : 2 ≤ σ} {l x : Blk} {C h A : ℝ}
local notation "V" => BMS.Field σ hσ (Singleton.singleton l)

def meshBudget (M : ℕ) (C h : ℝ) (φ : V) :=
  1 + h^4 + C * gradientEnergy φ + quartic M ∅ φ

lemma meshBudget_pos (M : ℕ) (hC : 0 ≤ C) (φ : V) : 0 < meshBudget M C h φ := by
  have := CubeSobolev.gradient_nn φ
  unfold meshBudget quartic
  positivity

lemma meshBudget_zero (hM : Odd M) :
    meshBudget M C h (0 : V) = 1+h^4 := by
  simp [meshBudget,Contour.quartic_zero hM,gradientEnergy]

lemma envelope_sum (hM : Odd M) (C h : ℝ) (φ : V) :
    (∑ z ∈ sites M l.pos, envelope C h φ (point M z).ofLp) / (M:ℝ)^3 =
      meshBudget M C h φ := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM.pos
  have hu : (Finset.univ : Finset (↥({l} : Finset Blk))) = {⟨l,Finset.mem_singleton_self l⟩} := by
    ext b; simp [Subtype.ext_iff,Finset.mem_singleton.mp b.property]
  unfold envelope meshBudget quartic
  rw [Finset.sum_add_distrib,Finset.sum_const,volume hM,nsmul_eq_mul,Nat.cast_pow,add_div,
    mul_div_cancel_left₀ _ (by positivity),hu,Finset.sum_singleton,sampleSet,Finset.sdiff_empty]
  rfl

lemma envelope_shrink (ho : Odd L) (hM : Odd M) (hx : up (L := L) x = l)
    (hC : 0 ≤ C) (φ : V) :
    (∑ z ∈ sites M x.pos, envelope C h φ (point (M*L) z).ofLp) / (M:ℝ)^3 ≤
      (L:ℝ)^3 * meshBudget (M*L) C h φ := by
  have hsub : sites M x.pos ⊆ sites (M*L) l.pos := by
    intro z hz
    rw [mem_sites_iff_index (hM.mul ho),blockIndex_mul ho hM,(mem_sites_iff_index hM _ _).mp hz]
    rw [← up_index, hx]
  have hl : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  rw [← envelope_sum (hM.mul ho),Nat.cast_mul,mul_pow,← div_div,mul_div_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => zero_le_one.trans (env_one hC _ _)) (by positivity)

lemma jets_average (M : ℕ) (S : Finset Site) (φ : V) (a : Site → ℝ)
    (f : Site → V → ℂ)
    (hf : ∀ z ∈ S, Jets (directionNorm σ hσ {l}) φ h n (A * a z) (f z)) :
    Jets (directionNorm σ hσ {l}) φ h n (A * ((∑ z ∈ S, a z) / (M:ℝ)^3))
      (fun ψ => (∑ z ∈ S, f z ψ) / (M:ℂ)^3) := by
  have hj := jets_sum (a := fun z => A * a z) S hf
  have he : ‖((M:ℂ)^3)⁻¹‖ ≤ ((M:ℝ)^3)⁻¹ := by simp
  simp only [div_eq_inv_mul]
  exact (times hj he).mono (by rw [← Finset.mul_sum,mul_left_comm])

end
end ConformalQFT.Lattice.Mesh
