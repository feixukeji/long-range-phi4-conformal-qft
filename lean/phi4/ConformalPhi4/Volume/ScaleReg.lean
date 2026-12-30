import ConformalPhi4.Volume.B1
import ConformalPhi4.BMSOrbitRegulator

/-! Intrinsic large-field regulator and its contraction under scaling. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {a L : ℕ} {κ : ℝ} {φ : Sm} {x : Blk}

def siteG (κ : ℝ) (φ : Sm) (i : Site a) := G 6 κ φ (block 0 (rep i))
def reg (κ : ℝ) (X : Finset (Site a)) (φ : Sm) := ∏ i ∈ X, siteG κ φ i

lemma G_le {κ τ : ℝ} (h : κ ≤ τ) (φ : Sm) (x : Blk) : G 6 κ φ x ≤ G 6 τ φ x := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h
    (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))

lemma siteG_one (hk : 0 ≤ κ) (φ : Sm) (i : Site a) : 1 ≤ siteG κ φ i := by
  simpa [G,siteG] using G_le hk φ (block 0 (rep i))

lemma reg_pos (κ : ℝ) (X : Finset (Site a)) (φ : Sm) : 0 < reg κ X φ :=
  prod_pos (fun _ _ => Real.exp_pos _)

lemma reg_mono {X Y : Finset (Site a)} (hk : 0 ≤ κ) (h : X ⊆ Y) (φ : Sm) :
    reg κ X φ ≤ reg κ Y φ := prod_le_prod_of_subset_of_one_le h
      (fun _ _ => (Real.exp_pos _).le) (fun _ _ _ => siteG_one hk _ _)

theorem G_periodic [NeZero a] (hφ : φ ∈ periodicSet a) {i : Site a}
    (hi : residue a x = i) (κ : ℝ) : G 6 κ φ x = siteG κ φ i := by
  let t := rep i - x.pos
  have ht : reduce a t = 0 := by
    rw [show reduce a t = reduce a (rep i) - residue a x by funext j; exact Int.cast_sub _ _,
      hi,reduce_rep,sub_self]
  have he : (translateBlock t x).pos = rep i := by
    change x.pos + (rep i - x.pos) = rep i; abel
  have hc : cb (block 0 (rep i)) = cb (translateBlock t x) := by
    unfold cb; rw [he]; rfl
  have hm (b) : qI (block 0 (rep i)) (pa b) φ = qI x (pa b) φ := by
    unfold qI
    rw [hc]
    refine translate_block_int t x (fun y _ => ?_)
    have hs : shiftSmooth (offset t) (pa b φ) = pa b φ := by
      rw [← pa_shiftSmooth,offset_periodic hφ ht]
    have hp := congrArg (fun ψ : Sm => (ψ:E3 → ℝ) (y+offset t)) hs
    rw [shiftSmooth_apply,add_sub_cancel_right] at hp
    rw [hp]
  simp only [siteG,G,hm]

variable [NeZero a] [NeZero L] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

lemma reg_lift (hφ : φ ∈ periodicSet a) {X : Finset (Site a)} {f : Site a → Grid}
    (hx : Lift X f) (κ : ℝ) :
    reg κ X φ = largeReg κ (restrictSmooth 6 (by decide) (X.image (block 0 ∘ f)) φ) := by
  have hi : Set.InjOn (block 0 ∘ f) X := fun _ hu _ hv h => hx.injOn hu hv (congrArg Blk.pos h)
  rw [largeReg_restrictSmooth,prod_image hi]
  exact prod_congr rfl fun i hi => (G_periodic hφ (x := block 0 (f i)) (hx.sectionOn i hi) κ).symm

theorem reg_scale_six (A : D.Dynamics P ε) (X : Finset (Site a)) (φ : Sm) :
    (∏ x ∈ children P.L X, G 6 (6*P.κ) (down P.L ε φ) (lower P.L rep x)) ≤ reg P.κ X φ := by
  let Y := (children P.L X).image (lower P.L rep)
  let Z := X.image (upper rep)
  have hy : ∀ y ∈ Y, y.lev = 0 := by
    intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; rfl
  have hz : ∀ y ∈ Z, y.lev = 1 := upper_level _ _
  have hs : ∀ y ∈ Y, up (L := P.L) y ∈ Z := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [up_lower]
    exact mem_image_of_mem _ (mem_child_chart.mp hi)
  let v := restrictSmooth 6 (by decide) Z φ
  have he := (gradientEnergy_shrink P.odd A.S.rg.hσ hs hy hz (scalingDimension ε) v).trans
    (mul_le_mul_of_nonneg_left (energy_subset v _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hc : 3 * (P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2 := by
    apply le_trans _ P.reg
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le P.L1.le ?_) (by norm_num)
    unfold scalingDimension
    linarith [A.S.small.range.2]
  have hn : 0 ≤ gradientEnergy v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> first | exact le_rfl | exact sq_nonneg _
  have hk := P.κp
  have h : largeReg (6*P.κ) (shrinkField P.odd (scalingDimension ε) hs v) ≤ largeReg P.κ v := by
    unfold largeReg
    rw [Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 6*P.κ)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hk.le hn)]
  unfold v at h
  rw [shrinkField_restrictSmooth,largeReg_restrictSmooth,largeReg_restrictSmooth,
    prod_image (lower_inj reduce_rep).injOn,prod_image (upper_inj reduce_rep).injOn] at h
  exact h

theorem periodic_large (ha : 3 ≤ a) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (27*P.κ) (27*P.κ')) (X : Finset (Site a)) (φ : Sm) :
    let F := fun ζ => ∏ x ∈ children P.L X, G 6 P.κ (ζ+down P.L ε φ) (lower P.L rep x)
    Integrable F γ ∧ (∫ ζ, F ζ ∂γ) ≤ 2 ^ (children P.L X).card * reg P.κ X φ := by
  have h := periodic_B1 ha law H .large (down P.L ε φ) (children P.L X)
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact (prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun x _ => G_le (by linarith [P.κp] : 2*P.κ ≤ 6*P.κ) _ _)).trans (reg_scale_six A X φ)

theorem periodic_triple (ha : 3 ≤ a) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ')) (X : Finset (Site a)) (φ : Sm) :
    let F := fun ζ => ∏ x ∈ children P.L X, G 6 (3*P.κ) (ζ+down P.L ε φ) (lower P.L rep x)
    Integrable F γ ∧ (∫ ζ, F ζ ∂γ) ≤ 2 ^ (children P.L X).card * reg P.κ X φ := by
  rw [show 81*P.κ = 27*(3*P.κ) by ring,show 81*P.κ' = 27*(3*P.κ') by ring] at H
  have h := periodic_B1 ha law H .large (down P.L ε φ) (children P.L X)
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simp only [Mode.cost,show 2*(3*P.κ) = 6*P.κ by ring]
  exact reg_scale_six A X φ

end
end ConformalPhi4.Volume
