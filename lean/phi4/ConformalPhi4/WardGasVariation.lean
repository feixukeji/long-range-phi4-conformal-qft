import ConformalPhi4.WardBulkMark

/-! A first variation splits into a finite family of partial variations.
The rule holds for the entire finite gas without a nonvanishing
assumption on the background weights. -/
open Finset
namespace ConformalPhi4.BMS.BulkGas
noncomputable section
open Polymer Cluster Extraction Ins Classical
set_option maxHeartbeats 1200000
variable {ι α : Type} {T : ι → ι → Prop} {Λ : Finset ι} {y : ι}

def Splits (Λ : Finset ι) (f : ℂ → ℂ) (g : ι → ℂ → ℂ) :=
  ∃ d : ι → ℂ, HasDerivAt f (∑ i ∈ Λ, d i) 0 ∧
    ∀ i ∈ Λ, g i 0 = f 0 ∧ HasDerivAt (g i) (d i) 0

namespace Splits
variable {f f' : ℂ → ℂ} {g g' : ι → ℂ → ℂ}

lemma const (Λ : Finset ι) (c : ℂ) :
    Splits Λ (fun _ => c) (fun _ _ => c) :=
  ⟨fun _ => 0,by simpa using hasDerivAt_const (0:ℂ) c,fun _ _ => ⟨rfl,hasDerivAt_const _ _⟩⟩

lemma add (h : Splits Λ f g) (h' : Splits Λ f' g') :
    Splits Λ (fun t => f t + f' t) (fun i t => g i t + g' i t) := by
  obtain ⟨d,hf,hg⟩ := h
  obtain ⟨d',hf',hg'⟩ := h'
  refine ⟨fun i => d i + d' i,?_,fun i hi =>
    ⟨congrArg₂ (· + ·) (hg i hi).1 (hg' i hi).1,(hg i hi).2.add (hg' i hi).2⟩⟩
  rw [sum_add_distrib]
  exact hf.add hf'

lemma mul (h : Splits Λ f g) (h' : Splits Λ f' g') :
    Splits Λ (fun t => f t * f' t) (fun i t => g i t * g' i t) := by
  obtain ⟨d,hf,hg⟩ := h
  obtain ⟨d',hf',hg'⟩ := h'
  refine ⟨fun i => d i*f' 0 + f 0*d' i,?_,fun i hi =>
    ⟨congrArg₂ (· * ·) (hg i hi).1 (hg' i hi).1,?_⟩⟩
  · rw [sum_add_distrib,← sum_mul,← mul_sum]
    exact hf.mul hf'
  rw [← (hg' i hi).1,← (hg i hi).1]
  exact (hg i hi).2.mul (hg' i hi).2

lemma sum {u : α → ℂ → ℂ} {v : α → ι → ℂ → ℂ} (S : Finset α)
    (h : ∀ a ∈ S, Splits Λ (u a) (v a)) :
    Splits Λ (fun t => ∑ a ∈ S, u a t) (fun i t => ∑ a ∈ S, v a i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using const Λ 0
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun _ hx => h _ (mem_insert_of_mem hx))

lemma prod {u : α → ℂ → ℂ} {v : α → ι → ℂ → ℂ} (S : Finset α)
    (h : ∀ a ∈ S, Splits Λ (u a) (v a)) :
    Splits Λ (fun t => ∏ a ∈ S, u a t) (fun i t => ∏ a ∈ S, v a i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using const Λ 1
  | @insert a S ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun _ hx => h _ (mem_insert_of_mem hx))

lemma combine (h : Splits Λ f g) (d : ι → ℂ) (hd : ∀ i ∈ Λ, HasDerivAt (g i) (d i) 0) :
    HasDerivAt f (∑ i ∈ Λ, d i) 0 := by
  obtain ⟨w,hf,hg⟩ := h
  rw [sum_congr (rfl : Λ = Λ) (fun i hi => (hd i hi).unique (hg i hi).2)]
  exact hf

theorem gas {u : ℂ → ι → ℂ} {v : ι → ℂ → ι → ℂ}
    {K : ℂ → Finset ι → ℂ} {k : ι → ℂ → Finset ι → ℂ}
    (h : ∀ i ∈ Λ, Splits Λ (fun t => u t i) (fun y t => v y t i))
    (hk : ∀ Y ⊆ Λ, Y.Nonempty → Splits Λ (fun t => K t Y) (fun y t => k y t Y)) :
    Splits Λ (fun t => gasOn T Λ (u t) (K t))
      (fun y t => gasOn T Λ (v y t) (k y t)) := by
  unfold gasOn
  apply Splits.sum
  intro S hs
  exact (Splits.prod _ (fun _ hi => h _ (mem_sdiff.mp hi).1)).mul (Splits.prod _
    (fun Y hy => hk _ ((mem_fams.mp hs).1 Y hy) ((mem_fams.mp hs).2.1 Y hy)))

end Splits
end
end ConformalPhi4.BMS.BulkGas
