import ConformalPhi4.Point.Labels

/-! 每个标记方向的仿射性给出混合系数的精确缩放。
允许在所有方向取不同半径。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
set_option maxHeartbeats 1200000
variable {ι E F : Type} [DecidableEq ι] [AddCommGroup E] [AddCommGroup F]
  [Module ℂ E] [Module ℂ F] {s : Finset ι} {i : ι}

lemma coeff_scale (c : ℂ) (p : Finset ι → F) (s : Finset ι) :
    coeff (fun t => c • p t) s = c • coeff p s := by
  rw [coeff,coeff,smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm ..

lemma mixed_congr (g : E → F) (x : E) {u v : ι → E} (h : ∀ j ∈ s, u j = v j) :
    mixed g x u s = mixed g x v s := by
  refine coeff_congr fun t ht => ?_
  rw [corners,corners,sum_congr rfl (fun j hj => h j (ht hj))]

def scaled (v : ι → E) (c : ι → ℂ) := fun i => c i • v i

def Separate (f : E → F) (x : E) (v : ι → E) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ c : ι → ℂ, ∀ a : ℂ,
    let k := corners x (scaled v c) t
    f (k + a • v i) - f k = a • (f (k + v i) - f k)

variable {f : E → F} {x : E} {v : ι → E}

lemma Separate.change (h : Separate f x v s) (hi : i ∈ s)
    (c d : ι → ℂ) (hd : d i = 1) (he : ∀ j ≠ i, c j = d j) :
    mixed f x (scaled v c) s = c i • mixed f x (scaled v d) s := by
  rw [← insert_erase hi,mixed_insert _ _ _ (notMem_erase _ _),
    mixed_insert f x (scaled v d) (notMem_erase _ _),← coeff_scale]
  refine coeff_congr fun t ht => ?_
  have hi' : i ∉ t := fun h => (mem_erase.mp (ht h)).1 rfl
  have hh : corners x (scaled v d) t = corners x (scaled v c) t := by
    unfold corners scaled
    rw [sum_congr (s₁ := t) (s₂ := t) rfl
      (fun j hj => congrArg (· • v j) (he j (mem_erase.mp (ht hj)).1).symm)]
  rw [hh,show scaled v d i = v i by rw [scaled,hd,one_smul]]
  exact h i hi t (ht.trans (erase_subset ..)) hi' c (c i)

theorem Separate.scale (h : Separate f x v s) (c : ι → ℂ) :
    mixed f x (scaled v c) s = (∏ i ∈ s, c i) • mixed f x v s := by
  let u := fun (t : Finset ι) i => if i ∈ t then c i else 1
  have he (t : Finset ι) (ht : t ⊆ s) :
      mixed f x (scaled v (u t)) s = (∏ i ∈ t, c i) • mixed f x v s := by
    induction t using Finset.induction_on with
    | empty =>
      rw [prod_empty,one_smul]
      exact mixed_congr _ _ (fun j _ => by simp [scaled,u])
    | @insert i t hi ih =>
      have hu := h.change (ht (mem_insert_self ..)) (u (insert i t)) (u t)
        (by simp [u,hi]) (by intro j hj; simp [u,hj])
      rw [hu,ih ((subset_insert _ _).trans ht),prod_insert hi,mul_smul]
      simp [u]
  exact (mixed_congr f x (s := s) (u := scaled v c) (v := scaled v (u s))
    (by intro i hi; simp [scaled,u,hi])).trans (he s subset_rfl)

end
end ConformalPhi4.Point.Labels
