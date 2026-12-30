import ConformalPhi4.Volume.TerminalValue

/-! The effect of a remote boundary is a two-hole log. There is no
factor involving the size of the added boundary. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Cluster GasLog Polymer Extraction Ins Classical

variable {ι μ : Type} {T : ι → ι → Prop} {T' : μ → μ → Prop}
  {Λ Γ X : Finset ι} {v : ι → ℝ} {k : Finset ι → ℝ} {θ δ : ℝ} {d : ℕ}

def Buffered (T : ι → ι → Prop) (Λ Γ X : Finset ι) (d : ℕ) :=
  ∀ Y ∈ bridges T Λ (nbr T Λ X) (Λ \ Γ), d ≤ 2*Y.card

lemma boundary_log (hΓ : Γ ⊆ Λ) (T : ι → ι → Prop) (X : Finset ι) (z : Finset ι → ℝ) :
    holeLog T Λ z (nbr T Λ X) - holeLog T Γ z (nbr T Γ X) =
      crossLog T Λ z (nbr T Λ X) (Λ \ Γ) := by
  have he : Λ \ (nbr T Λ X ∪ (Λ \ Γ)) = Γ \ nbr T Γ X := by
    ext i
    simp only [mem_sdiff,mem_union,nbr,mem_filter]
    grind
  unfold crossLog holeLog
  rw [Finset.sdiff_sdiff_eq_self hΓ,he]
  ring

theorem EndGas.restrict (H : EndGas T Λ v k δ θ) (hΓ : Γ ⊆ Λ) : EndGas T Γ v k δ θ := by
  have h := H.hyp
  refine ⟨⟨h.refl,h.symm,fun x hx => ?_,h.d2,fun Y hy => h.bd Y (hy.trans hΓ),
    fun x hx => ?_,h.θ_le,h.ρ_gt⟩,fun x hx => H.cost _ (hΓ hx),H.supp,H.pos,H.small⟩
  · exact (card_le_card (filter_subset_filter _ hΓ)).trans (h.deg x (hΓ hx))
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.mpr hΓ))
    (fun _ _ _ => by positivity)).trans (h.sum x (hΓ hx))

theorem EndGas.boundary (H : EndGas T Λ v k δ θ) (hΓ : Γ ⊆ Λ) (hx : X ⊆ Γ)
    (hd : Buffered T Λ Γ X d) :
    |endRatio T Λ v k X - endRatio T Γ v k X| ≤
      2^X.card * (2/Real.log 2) * (6*θ/2^d) := by
  have hr := H.restrict hΓ
  have hx' := hx.trans hΓ
  have hθ := H.pos
  refine exp_close (H.formula hx').2.1 (hr.formula hx).2.1 (H.upper_log hx')
    (hr.upper_log hx) ?_ (by positivity)
  rw [(H.formula hx').2.2,(hr.formula hx).2.2,sub_sub_sub_cancel_left,abs_sub_comm,
    boundary_log hΓ,← mul_div_assoc]
  have hl := BMS.Orbit.layer_number
  have hn (Z) (hz : ¬ Conn T Z) (_ : ℝ) : activity v k Z = 0 := by rw [activity,H.supp _ hz,zero_mul]
  have he := (Jet.norm_le_J _ _).trans (crossLog_decay (a := fun Y _ => activity v k Y)
    H.hyp hn H.pos (by exact_mod_cast hl) _ _ hd).2
  simp only [Complex.norm_real,Real.norm_eq_abs] at he
  have hcard : ((nbr T Λ X).card:ℝ) ≤ 27 * X.card := by exact_mod_cast card_nbr H.hyp.deg hx'
  refine he.trans (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ X.card * (6*θ) by positivity)]

variable {f : ι → μ} (hf : Function.Injective f)
    (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
include hf ht

lemma fams_image : fams T' (Λ.image f) = (fams T Λ).image (image (image f)) := by
  rw [fams,fams,powerset_image,powerset_image,filter_image]
  refine congrArg _ (filter_congr fun C hc => ?_)
  have hu (Y) (hy : Y ∈ C) : Y ⊆ Λ := mem_powerset.mp (mem_powerset.mp hc hy)
  have he := Reindex.compatible hf ht hu
  rw [Fam,Fam]
  exact and_congr (by simp) he

theorem outside_image (hx : X ⊆ Λ) (c : ℝ) {k' : Finset μ → ℝ}
    (hk : ∀ Y ⊆ Λ, k' (Y.image f) = k Y) :
    outsideGas T' (Λ.image f) (fun _ => c) k' (X.image f) = outsideGas T Λ (fun _ => c) k X := by
  unfold outsideGas gOut
  rw [fams_image hf ht,filter_image,sum_image (image_injective (image_injective hf)).injOn]
  refine sum_congr (filter_congr fun C hc => ?_) (fun C hc => ?_)
  · rw [forall_mem_image]
    exact forall_congr' fun Y => forall_congr' fun hy => Reindex.apart ht hx ((mem_fams.mp hc).1 Y hy)
  · rw [Reindex.union_image,← image_union,← image_sdiff _ _ hf,prod_image hf.injOn,
      prod_image (image_injective hf).injOn]
    exact congrArg (_ * ·) (prod_congr rfl fun Y hy => hk Y
      ((mem_fams.mp (mem_filter.mp hc).1).1 Y hy))

theorem ratio_image (hx : X ⊆ Λ) (c : ℝ) {k' : Finset μ → ℝ}
    (hk : ∀ Y ⊆ Λ, k' (Y.image f) = k Y) :
    endRatio T' (Λ.image f) (fun _ => c) k' (X.image f) = endRatio T Λ (fun _ => c) k X := by
  have he := outside_image hf ht (empty_subset _) c hk
  rw [image_empty] at he
  rw [endRatio,endRatio,outside_image hf ht hx c hk,he]

end
end ConformalPhi4.Volume
