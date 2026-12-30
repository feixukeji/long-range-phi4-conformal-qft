import ConformalPhi4.WardFillIdentity

/-! Commuting the two unit collections at the level of coefficients. -/
open Finset
namespace ConformalPhi4.BMS.Fill
noncomputable section
open Cluster Polymer Extraction Ins Classical
set_option maxHeartbeats 1100000
variable {ι : Type} {T : ι → ι → Prop} {B X Y Λ : Finset ι}
  {v : ι → ℂ} {K w : Finset ι → ℂ}

lemma out_self (hr : ∀ x, T x x) (Λ : Finset ι) (v : ι → ℂ) (K : Finset ι → ℂ) :
    gOut T Λ v K Λ = 1 := by
  rw [gOut_gas hr,sdiff_self,gasOn,sum_eq_single_of_mem ∅]
  · simp
  · exact mem_fams.mpr ⟨by simp,by simp [Fam]⟩
  · intro C hc hn
    obtain ⟨Y,hY⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨hZ,hF⟩ := mem_fams.mp hc
    obtain ⟨y,hy⟩ := hF.1 Y hY
    exact (notMem_empty y (hZ Y hY hy)).elim

lemma insertion_ext (hr : ∀ x, T x x) {f g : Finset ι → ℂ}
    (he : ∀ Λ, insertOne T Λ v K f = insertOne T Λ v K g) (X : Finset ι) : f X = g X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have h := he X
    have hm : X ∈ X.powerset := mem_powerset.mpr subset_rfl
    have ha : ∑ Y ∈ X.powerset.erase X, f Y * gOut T X v K Y =
        ∑ Y ∈ X.powerset.erase X, g Y * gOut T X v K Y := by
      refine sum_congr rfl fun Y hY => ?_
      obtain ⟨hne,hmem⟩ := mem_erase.mp hY
      rw [ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hmem,hne⟩)]
    rw [insertOne,insertOne,← add_sum_erase _ _ hm,← add_sum_erase _ (fun Y =>
      g Y * gOut T X v K Y) hm,ha,out_self hr,mul_one,mul_one] at h
    exact add_right_cancel h

lemma pair_comm (hs : ∀ x y, T x y → T y x) (Λ : Finset ι) (v : ι → ℂ)
    (K f g : Finset ι → ℂ) :
    insertTwo T Λ v K f g = insertTwo T Λ v K g f := by
  simp only [insertTwo,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  have he : Apart T Y X ↔ Apart T X Y := ⟨apart_symm hs,apart_symm hs⟩
  rw [he,union_comm Y X]
  split <;> ring

def doubleUnit (T : ι → ι → Prop) (v : ι → ℂ) (K : Finset ι → ℂ) (B C : Finset ι) :=
  joinAt T B v K (fun X => unitA T X v K C X)

lemma doubleUnit_off {C : Finset ι} (hn : ¬ (B ⊆ X ∧ C ⊆ X)) :
    doubleUnit T v K B C X = 0 := by
  by_contra h
  refine hn ⟨join_contains h,?_⟩
  obtain ⟨Y,hY,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hw : unitA T Y v K C Y ≠ 0 := fun h₀ => he (by simp [h₀])
  exact (unit_contains hw).trans (mem_powerset.mp hY)

lemma doubleUnit_eq (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x) {C : Finset ι}
    (hb : B ⊆ Λ) (hc : C ⊆ Λ) (v : ι → ℂ) (K : Finset ι → ℂ) :
    gasOn T Λ v K = insertTwo T Λ v K (unitA T Λ v K B) (unitA T Λ v K C) +
      insertOne T Λ v K (doubleUnit T v K B C) := by
  have h := contact_split hr hs hb v K (unitA T Λ v K C)
  refine (gas_unit hr hs hc v K).trans (h.trans (congrArg (_ + ·) ?_))
  refine sum_congr rfl fun X hX => congrArg (· * _) ?_
  exact join_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ hY =>
    unit_local (hY.trans (mem_powerset.mp hX)) _ _ _) _

theorem doubleUnit_comm (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x)
    (v : ι → ℂ) (K : Finset ι → ℂ) (B C X : Finset ι) :
    doubleUnit T v K B C X = doubleUnit T v K C B X := by
  refine insertion_ext (v := v) (K := K) hr (fun Λ => ?_) X
  by_cases h : B ⊆ Λ ∧ C ⊆ Λ
  · have h₀ := (doubleUnit_eq hr hs h.1 h.2 v K).symm.trans (doubleUnit_eq hr hs h.2 h.1 v K)
    rw [pair_comm hs Λ v K (unitA T Λ v K B) (unitA T Λ v K C)] at h₀
    exact add_left_cancel h₀
  refine sum_congr rfl fun Y hY => ?_
  have hh := mem_powerset.mp hY
  rw [doubleUnit_off (fun h' => h ⟨h'.1.trans hh,h'.2.trans hh⟩),
    doubleUnit_off (fun h' => h ⟨h'.2.trans hh,h'.1.trans hh⟩)]

end
end ConformalPhi4.BMS.Fill
