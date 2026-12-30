import ConformalQFT.SpinUniquenessCone

/-! Equivalence of the subring description with ordinary partitions of
the incident half-edges. In the concrete vertex decomposition all blocks
have even cardinality. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι]

def partition (H : Subring (ι → Bit)) : Setoid ι where
  r i j := ∀ u ∈ H, u i = u j
  iseqv := ⟨fun _ _ _ => rfl,fun h u hu => (h u hu).symm,
    fun h h' u hu => (h u hu).trans (h' u hu)⟩

def compatible (P : Setoid ι) (u : ι → Bit) := ∀ i j, P.r i j → u i = u j

def evenBlocks (P : Setoid ι) :=
  ∀ i, Even ((Finset.univ.filter (fun j => P.r i j)).card)

def block (H : Subring (ι → Bit)) (i : ι) : ι → Bit :=
  fun j => if (partition H).r i j then 1 else 0

lemma block_mem (H : Subring (ι → Bit)) (i : ι) : block H i ∈ H := by
  let ψ (r : ι → Bit) := if r i = 1 then r else 1-r
  have hψ (r : ι → Bit) (hr : r ∈ colors H) : ψ r ∈ H := by
    have hm := (mem_colors _ _).mp hr
    unfold ψ
    split
    · exact hm
    · exact H.sub_mem H.one_mem hm
  have he : block H i = ∏ r ∈ colors H, ψ r := by
    funext j
    rw [Finset.prod_apply, block]
    by_cases hij : (partition H).r i j
    · rw [if_pos hij]
      symm
      refine Finset.prod_eq_one fun r hr => ?_
      have h := hij r ((mem_colors _ _).mp hr)
      rcases bit_cases (r i) with ht|ht <;> simp [ψ,ht,← h]
    · rw [if_neg hij]
      change ¬∀ r ∈ H, r i = r j at hij
      push Not at hij
      obtain ⟨r,hr,hne⟩ := hij
      symm
      refine Finset.prod_eq_zero ((mem_colors _ _).mpr hr) ?_
      rcases bit_cases (r i) with ht|ht <;> rcases bit_cases (r j) with hu|hu <;>
        simp [ψ,ht,hu] at hne ⊢
  rw [he]
  exact H.prod_mem hψ

lemma compatible_iff (H : Subring (ι → Bit)) (u : ι → Bit) :
    compatible (partition H) u ↔ u ∈ H := by
  refine ⟨fun hu => ?_,fun hu _ _ h => h u hu⟩
  let S := Finset.univ.filter fun i => u i = 1
  have he : u = 1 - ∏ i ∈ S, (1 - block H i) := by
    funext j
    rw [Pi.sub_apply,Pi.one_apply,Finset.prod_apply]
    rcases bit_cases (u j) with h|h
    · rw [h, Finset.prod_eq_one,sub_self]
      intro i hi
      have hn : ¬(partition H).r i j := fun hij => zero_ne_one
        (h.symm.trans ((hu i j hij).symm.trans (Finset.mem_filter.mp hi).2))
      simp [block,hn]
    · have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [h,Finset.prod_eq_zero hj,sub_zero]
      simp [block]
  rw [he]
  exact H.sub_mem H.one_mem (H.prod_mem fun i _ => H.sub_mem H.one_mem (block_mem H i))

lemma even_of_sum (H : Subring (ι → Bit)) (h : ∀ u ∈ H, ∑ i, u i = 0) :
    evenBlocks (partition H) := by
  intro i
  have ht := h _ (block_mem H i)
  unfold block at ht
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp ht)

/-- A two-replica single-site moment is a positive linear combination of
the tensors that force one color per block of an even partition. -/
theorem vertex_partitions (ι : Type) [Fintype ι] (a : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Setoid ι) (w : J → ℝ),
      (∀ j, evenBlocks (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ u : ι → Bit, vertex a g u = ∑ j, if compatible (P j) u then w j else 0 := by
  obtain ⟨J,hJ,H,w,he,hw,hm⟩ := vertex_mixture a hg (fun i : ι => Pi.evalRingHom (fun _ => Bit) i)
  refine ⟨J,hJ,fun j => partition (H j),w,fun j => even_of_sum _ (he j),hw,fun u => ?_⟩
  refine (hm u).trans (Finset.sum_congr rfl fun j _ => ?_)
  simp only [compatible_iff,mask,mul_ite,mul_one,mul_zero]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
