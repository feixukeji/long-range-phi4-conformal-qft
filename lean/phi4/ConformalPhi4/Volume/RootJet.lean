import ConformalPhi4.Volume.PlainJet

/-! Removing distant sites controls the full two-jet. When the field
direction is supported there, the comparison term is constant. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS GasLog Jet Cluster Classical

variable {ι : Type} {T : ι → ι → Prop} {Λ Γ X : Finset ι}
  {v : ι → ℝ → ℝ} {k : Finset ι → ℝ → ℝ} {δ θ : ℝ} {d : ℕ}

def FixedOn (Γ : Finset ι) (v : ι → ℝ → ℝ) (k : Finset ι → ℝ → ℝ) : Prop :=
  (∀ i ∈ Γ, ∀ s, v i s = v i 0) ∧ (∀ Y ⊆ Γ, ∀ s, k Y s = k Y 0)

lemma FixedOn.ratio (h : FixedOn Γ v k) (T : ι → ι → Prop) (X : Finset ι) :
    lineRatio T Γ v k X = fun _ => lineRatio T Γ v k X 0 := by
  have he (Y : Finset ι) (s) :
      outsideGas T Γ (fun i => v i s) (fun W => k W s) Y =
      outsideGas T Γ (fun i => v i 0) (fun W => k W 0) Y := by
    refine sum_congr rfl fun C hc => congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun W hw => ?_)
    · dsimp only; rw [h.1 i (mem_sdiff.mp hi).1 s]
    exact h.2 W ((Extraction.mem_fams.mp (mem_filter.mp hc).1).1 W hw) s
  funext s
  rw [lineRatio,lineRatio,endRatio,endRatio,he _ s,he _ s]

variable (H : JetGas T Λ v k δ θ)
include H

theorem JetGas.restrict (hΓ : Γ ⊆ Λ) : JetGas T Γ v k δ θ := by
  obtain ⟨z,h⟩ := H.hyp
  refine ⟨⟨z,h.refl,h.symm,fun x hx => ?_,h.d2,fun Y hy => h.bd Y (hy.trans hΓ),
    fun x hx => ?_,h.θ_le,h.ρ_gt⟩,fun x hx => H.cost _ (hΓ hx),H.supp,H.pos,H.nonneg,H.small⟩
  · exact (card_le_card (filter_subset_filter _ hΓ)).trans (h.deg x (hΓ hx))
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.mpr hΓ))
    (fun Y hY _ => ?_)).trans (h.sum x (hΓ hx))
  exact mul_nonneg (by positivity) ((J_nonneg ..).trans
    (h.bd Y (mem_powerset.mp (mem_filter.mp hY).1)))

theorem JetGas.boundary (hΓ : Γ ⊆ Λ) (hx : X ⊆ Γ) (hd : Buffered T Λ Γ X d) :
    Jet.J (fun t => lineRatio T Λ v k X t - lineRatio T Γ v k X t) 0 ≤
      2^X.card * (8/Real.log 2) * (6*θ/2^d) := by
  have hr := H.restrict hΓ
  have hx' := hx.trans hΓ
  obtain ⟨_,h⟩ := H.hyp
  have ht := H.pos
  have hn (Z) (hz : ¬ Conn T Z) (s : ℝ) : lineGas v k Z s = 0 := by
    simp [lineGas,activity,H.supp _ hz]
  have hl := BMS.Orbit.layer_number
  have hb := (crossLog_decay h hn ht (by exact_mod_cast hl) _ _ hd).2
  have hcard : ((nbr T Λ X).card:ℝ) ≤ 27 * X.card := by exact_mod_cast card_nbr h.deg hx'
  have hq : Jet.J (fun s => logRatio T Λ v k X s - logRatio T Γ v k X s) 0 ≤ X.card * (6*θ/2^d) := by
    have he : (fun s => logRatio T Λ v k X s - logRatio T Γ v k X s) =
        (fun s => -(crossLog T Λ (fun Y => lineGas v k Y s) (nbr T Λ X) (Λ \ Γ):ℂ)) := by
      funext s; rw [logRatio,logRatio,← boundary_log hΓ,Complex.ofReal_sub]; ring
    rw [he,J_neg,← mul_div_assoc]
    refine hb.trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_) (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ X.card * (6*θ) by positivity)]
  rw [J_congr ((H.formula hx').fun_sub (hr.formula hx))]
  exact J_exp_compare (H.log_jet hx').1 (hr.log_jet hx).1
    ((hr.log_jet hx).2.trans (mul_le_mul_of_nonneg_left H.small (by positivity)))
    hq (by positivity) ((div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans
      ((le_add_of_nonneg_left H.nonneg).trans H.small))

theorem JetGas.extra_root (hΓ : Γ ⊆ Λ) (hx : X ⊆ Γ)
    (hd : Buffered T Λ Γ X d) (hf : FixedOn Γ v k) :
    let r := lineRatio T Λ v k X
    ‖deriv r 0‖ + ‖deriv (deriv r) 0‖/2 ≤
      2^X.card * (8/Real.log 2) * (6*θ/2^d) := by
  intro r
  have hb := H.boundary hΓ hx hd
  have he (b : ℂ) : deriv (fun s => r s - b) = deriv r := funext fun _ => deriv_sub_const _
  rw [hf.ratio T X,Jet.J,he] at hb
  exact (by linarith only [hb,norm_nonneg (r 0 - lineRatio T Γ v k X 0)])

end
end ConformalPhi4.Volume
