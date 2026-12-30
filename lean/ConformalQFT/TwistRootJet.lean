import ConformalQFT.TwistRootData

/-! Products with disjoint supports, connected sums, and enlargement of
the radius on changing the reference coupling. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Cluster Polymer Extraction ActBound JetN
open Volume (along Adj reg reg_pos Pol Activities)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local instance (priority := high) rootJetEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} {h t κ p r : ℝ} {X Y : Finset (Volume.Site a)} {u v : Sm → ℂ}

lemma JetBd.one (h κ : ℝ) : JetBd h κ (∅ : Finset (Volume.Site a)) (fun _ => 1) 1 := by
  intro φ _ f _
  unfold along
  exact ⟨contDiff_const,by simp [reg]⟩

lemma JetBd.mul (hu : JetBd h κ X u p) (hv : JetBd h κ Y v r) (hd : Disjoint X Y) :
    JetBd h κ (X ∪ Y) (fun ψ => u ψ * v ψ) (p*r) := by
  intro φ hp f hf
  obtain ⟨hd₁,h₁⟩ := hu φ hp f (hf.subset subset_union_left)
  obtain ⟨hd₂,h₂⟩ := hv φ hp f (hf.subset subset_union_right)
  refine ⟨hd₁.mul hd₂,(Jn_mul_le hd₁ hd₂ 0).trans ?_⟩
  rw [reg,prod_union hd,mul_mul_mul_comm p r]
  exact mul_le_mul h₁ h₂ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₁)

lemma JetBd.prod (S : Finset (Finset (Volume.Site a))) (hd : PW (Apart Adj) id S)
    {u : Activities a} {B : Pol a ℝ} (hu : ∀ X ∈ S, JetBd h κ X (u X) (B X)) :
    JetBd h κ (U S) (fun ψ => ∏ X ∈ S, u X ψ) (∏ X ∈ S, B X) := by
  intro φ hp f hf
  have hr (X) (hx : X ∈ S) := hu X hx φ hp f (hf.subset
    (fun _ hi => mem_U.mpr ⟨X,hx,hi⟩))
  have hs := fun X hx => (hr X hx).1
  refine ⟨contDiff_prod hs,(Jn_prod_le S hs 0).trans ?_⟩
  rw [Volume.reg_U hd,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun X hx => (hr X hx).2)

lemma JetBd.act {ι : Type} [DecidableEq ι] {s : ι → Finset (Volume.Site a)}
    {S : Finset ι} {V : Finset ι → Prop} {w : ι → ℝ} {G : Sm → Finset ι → ℂ}
    (hz : ∀ C ⊆ S, ¬ V C → ∀ φ, G φ C = 0)
    (hc : ∀ C ⊆ S, V C → C.Nonempty → JetBd h κ (supp s C) (fun φ => G φ C) (∏ i ∈ C, w i))
    (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => Extraction.act Adj s S (G φ) X) (nact Adj s S V w X) := by
  unfold nact Extraction.act
  refine JetBd.sum _ (u := fun C φ => G φ C) ?_
  intro C hC
  obtain ⟨⟨hm,ht⟩,he⟩ := by simpa only [mem_filter,mem_powerset] using hC
  by_cases hV : V C
  · rw [if_pos hV]
    exact he ▸ hc C hm hV ht.1
  rw [if_neg hV]
  exact (JetBd.zero h κ X).congr (fun φ _ => (hz C hm hV φ).symm)

lemma JetBd.enlarge (hu : JetBd h κ X u p) (ht : t ≤ 2*h) : JetBd t κ X u (2^9*p) := by
  intro φ hp f hf
  let y := (1/2:ℝ) • f
  have hy : Direction h X y := by
    refine ⟨?_,fun x hx => ?_⟩
    · simpa only [zero_add] using twisted_line (twisted_zero a) hf.1 (1/2)
    unfold y
    rw [map_smul_eq_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [hf.2 x hx]
  obtain ⟨hd,hb⟩ := hu φ hp y hy
  have he : along u φ f = fun s => along u φ y (2*s) := by
    funext s
    rw [along,along,show y = _ from rfl,smul_smul,show 2*s*(1/2) = s by ring]
  rw [he,mul_assoc]
  refine ⟨hd.comp (contDiff_const.mul contDiff_id),le_trans ?_
    (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^9))⟩
  unfold Jn
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range_succ_iff.mp hi
  rw [iteratedDeriv_comp_const_smul (hd.of_le (by exact_mod_cast hi')) (2:ℝ)]
  dsimp only
  rw [mul_zero,norm_smul,Real.norm_of_nonneg (by positivity),mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi') (by positivity)

end
end ConformalQFT.Lattice.Mesh.Quotient
