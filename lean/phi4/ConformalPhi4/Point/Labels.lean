import ConformalPhi4.Point.BareBounds

/-! §7 的任意多标记。用布尔立方体上的混合差分取平方零变量的系数。
复合公式不依赖多项式次数，重叠标签在共同锚块上消去。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
set_option maxHeartbeats 1600000
variable {ι E F G : Type} [DecidableEq ι] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  {s t : Finset ι} {i : ι}

def coeff (p : Finset ι → E) (s : Finset ι) :=
  ∑ t ∈ s.powerset, ((-1:ℤ)^(s \ t).card) • p t

lemma split_sum (p : Finset ι → E) (hi : i ∉ s) :
    ∑ t ∈ (insert i s).powerset, p t =
      ∑ t ∈ s.powerset, p t + ∑ t ∈ s.powerset, p (insert i t) := by
  have hn {t : Finset ι} (ht : t ∈ s.powerset) : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  rw [powerset_insert,sum_union,sum_image]
  · intro x hx y hy he
    simpa [hn hx,hn hy] using congrArg (fun u : Finset ι => u.erase i) he
  exact disjoint_left.mpr fun t ht he => by
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact hn ht (mem_insert_self ..)

@[simp] lemma coeff_empty (p : Finset ι → E) : coeff p ∅ = p ∅ := by simp [coeff]

lemma coeff_insert (p : Finset ι → E) (hi : i ∉ s) :
    coeff p (insert i s) = coeff (fun t => p (insert i t) - p t) s := by
  rw [coeff,split_sum _ hi,coeff,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hn : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  have h₀ : i ∉ s \ t := fun h => hi (mem_sdiff.mp h).1
  have h₁ : insert i s \ t = insert i (s \ t) := by ext a; simp; grind
  have h₂ : insert i s \ insert i t = s \ t := by ext a; simp; grind
  rw [h₁,h₂,card_insert_of_notMem h₀,pow_succ,mul_neg_one,neg_smul,smul_sub]
  abel

lemma coeff_congr {p q : Finset ι → E} (h : ∀ t ⊆ s, p t = q t) : coeff p s = coeff q s :=
  sum_congr rfl fun _ ht => congrArg (_ • ·) (h _ (mem_powerset.mp ht))

lemma coeff_sub (p q : Finset ι → E) :
    coeff (fun t => p t - q t) s = coeff p s - coeff q s := by
  simp only [coeff,smul_sub,sum_sub_distrib]

lemma coeff_zero (s : Finset ι) : coeff (fun _ => (0:E)) s = 0 := by simp [coeff]

lemma missing (p : Finset ι → E) (hi : i ∈ s)
    (h : ∀ t ⊆ s, i ∉ t → p (insert i t) = p t) : coeff p s = 0 := by
  conv_lhs => rw [← insert_erase hi,coeff_insert _ (notMem_erase _ _)]
  refine (coeff_congr (q := fun _ => 0) (fun t ht => ?_)).trans (coeff_zero _)
  exact sub_eq_zero.mpr (h t (ht.trans (erase_subset ..)) (fun hi => (mem_erase.mp (ht hi)).1 rfl))

theorem reconstruct (p : Finset ι → E) (s : Finset ι) :
    ∑ t ∈ s.powerset, coeff p t = p s := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    rw [split_sum _ hi,ih]
    have h : ∑ t ∈ s.powerset, coeff p (insert i t) =
        ∑ t ∈ s.powerset, coeff (fun u => p (insert i u) - p u) t := by
      exact sum_congr rfl fun t ht => coeff_insert _ (fun h => hi (mem_powerset.mp ht h))
    rw [h,ih,add_sub_cancel]

lemma unique (p q : Finset ι → E)
    (h : ∀ s, (∑ t ∈ s.powerset, q t) = p s) (s : Finset ι) : coeff p s = q s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he := (reconstruct p s).trans (h s).symm
    rw [← add_sum_erase _ (coeff p) (mem_powerset_self s),
      ← add_sum_erase _ q (mem_powerset_self s)] at he
    have ht : ∑ t ∈ s.powerset.erase s, coeff p t = ∑ t ∈ s.powerset.erase s, q t :=
      sum_congr rfl fun t ht => ih t (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp ht).2,(mem_erase.mp ht).1⟩)
    rw [ht] at he
    exact add_right_cancel he

def corners (x : E) (v : ι → E) (s : Finset ι) := x + ∑ i ∈ s, v i

def mixed (f : E → F) (x : E) (v : ι → E) := coeff (fun s => f (corners x v s))

lemma mixed_insert (f : E → F) (x : E) (v : ι → E) (hi : i ∉ s) :
    mixed f x v (insert i s) =
      coeff (fun t => f (corners x v t + v i) - f (corners x v t)) s := by
  unfold mixed
  rw [coeff_insert _ hi]
  refine coeff_congr fun t ht => ?_
  rw [corners,sum_insert (fun h => hi (ht h)),corners,add_comm (v i),add_assoc]

lemma mixed_single (f : E → F) (x : E) (v : ι → E) (i : ι) :
    mixed f x v {i} = f (x + v i) - f x := by
  rw [show ({i} : Finset ι) = insert i ∅ from rfl,mixed_insert _ _ _ (notMem_empty _),coeff_empty]
  simp [corners]

lemma mixed_zero (f : E → F) (x : E) (v : ι → E) (hi : i ∈ s) (h : v i = 0) :
    mixed f x v s = 0 := by
  apply missing _ hi
  exact fun t _ ht => by simp [corners,ht,h]

lemma mixed_overlap (f : E → F) (x : E) (v : ι → E) {j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h : ∀ y, f (y+v j+v i) - f (y+v j) = f (y+v i) - f y) :
    mixed f x v s = 0 := by
  rw [← insert_erase hi,mixed_insert _ _ _ (notMem_erase _ _)]
  refine missing _ (mem_erase.mpr ⟨hij.symm,hj⟩) ?_
  intro t _ ht
  have he : corners x v (insert j t) = corners x v t + v j := by
    rw [corners,corners,sum_insert ht,add_comm (v j),add_assoc]
  rw [he,h]

def groups (s : Finset ι) := s.powerset.erase ∅
def labels (Q : Finset (Finset ι)) := Q.biUnion id

lemma mem_groups {u : Finset ι} : u ∈ groups s ↔ u.Nonempty ∧ u ⊆ s := by
  simp [groups,Finset.nonempty_iff_ne_empty]

lemma mixed_rebuild (f : E → F) (x : E) (v : ι → E) (s : Finset ι) :
    corners (f x) (mixed f x v) (groups s) = f (corners x v s) := by
  have h : ∅ ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  have e : mixed f x v ∅ = f x := by simp [mixed,corners]
  rw [corners,groups,← e,add_sum_erase _ _ h]
  exact reconstruct _ _

lemma regroup (p : Finset (Finset ι) → G) (s : Finset ι) :
    (∑ t ∈ s.powerset, ∑ Q ∈ (groups t).powerset.filter (fun Q => labels Q = t), p Q) =
      ∑ Q ∈ (groups s).powerset, p Q := by
  have le {Q : Finset (Finset ι)} {t : Finset ι} (h : Q ⊆ groups t) :
      labels Q ⊆ t := biUnion_subset.mpr (fun _ hu => (mem_groups.mp (h hu)).2)
  rw [← sum_fiberwise_of_maps_to (s := (groups s).powerset) (t := s.powerset) (g := labels)
    (fun _ h => mem_powerset.mpr (le (mem_powerset.mp h)))]
  refine sum_congr rfl fun t ht => sum_congr ?_ fun _ _ => rfl
  ext Q
  simp only [mem_filter,mem_powerset]
  refine and_congr_left fun hQ => ⟨fun h u hu => mem_groups.mpr
    ⟨(mem_groups.mp (h hu)).1,((mem_groups.mp (h hu)).2.trans (mem_powerset.mp ht))⟩,fun h u hu => ?_⟩
  refine mem_groups.mpr ⟨(mem_groups.mp (h hu)).1,fun i hi => ?_⟩
  rw [← hQ]
  exact mem_biUnion.mpr ⟨u,hu,hi⟩

/-- 任意阶混合差分的复合公式。 -/
theorem composition (f : E → F) (g : F → G) (x : E) (v : ι → E) (s : Finset ι) :
    mixed (g ∘ f) x v s =
      ∑ Q ∈ (groups s).powerset.filter (fun Q => labels Q = s),
        mixed g (f x) (mixed f x v) Q := by
  refine unique _ (fun t => ∑ Q ∈ (groups t).powerset.filter (fun Q => labels Q = t),
    mixed g (f x) (mixed f x v) Q) ?_ s
  intro t
  rw [regroup,mixed,reconstruct,mixed_rebuild]; rfl

end
end ConformalPhi4.Point.Labels
