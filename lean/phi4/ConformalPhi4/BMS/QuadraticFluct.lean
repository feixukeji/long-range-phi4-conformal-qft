import ConformalPhi4.BMS.QuadraticInput

/-! 归并涨落项。含 K 的族只留下单个 K。纯 P 族按细块集编号，
二次项来自一个或两个细块。 -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.BMS.Order.Interpolation.Quad
open Flow Flow.FC Tiling Classical Polymer Cluster Extraction Reblock Joint
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option Elab.async false
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {K₁ ε : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

def leftTag (X : Finset Blk) : Finset Label := {.inl X}
def rightTag (X : Finset Blk) : Finset Label := (∅ : Finset (Finset Blk)).disjSum X

@[simp] lemma lLeft (X) : (leftTag X).toLeft = {X} := by ext; simp [leftTag]
@[simp] lemma lRight (X) : (leftTag X).toRight = ∅ := by ext; simp [leftTag]
@[simp] lemma rLeft (X) : (rightTag X).toLeft = ∅ := toLeft_disjSum
@[simp] lemma rRight (X) : (rightTag X).toRight = X := toRight_disjSum
@[simp] lemma lOcc (X) : occ (leftTag X) = X := by simp [occ,U]
@[simp] lemma rOcc (X) : occ (rightTag X) = X := by simp [occ,U]
@[simp] lemma lSupp (q : Blk → Blk) (X) : supp (cl q) (leftTag X) = X.image q := by
  rw [leftTag,supp,singleton_biUnion]; rfl
@[simp] lemma rSupp (q : Blk → Blk) (X) : supp (cl q) (rightTag X) = X.image q := by
  ext y
  simp only [supp,mem_biUnion,mem_image]
  constructor
  · rintro ⟨u|x,h,h'⟩
    · simp [rightTag] at h
    · exact ⟨x,inr_mem_disjSum.mp h,(mem_singleton.mp h').symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨.inr x,inr_mem_disjSum.mpr hx,mem_singleton_self _⟩

lemma right_conn (hl : 0 < L) (hz : IsPoly L 1 Z) (he : X.image (up (L := L)) = Z) :
    Conn (tch (Tch L) (cl (up (L := L)))) (rightTag X) := by
  let q := up (L := L)
  have hn : X.Nonempty := image_nonempty.mp (he.symm ▸ hz.1.1)
  obtain ⟨x,hx⟩ := hn
  refine ⟨⟨.inr x,inr_mem_disjSum.mpr hx⟩,fun A hA hne hc => subset_antisymm hA ?_⟩
  have hsub : A.toRight ⊆ X := fun _ h => inr_mem_disjSum.mp (hA (mem_toRight.mp h))
  have ha : A.toRight.Nonempty := by
    obtain ⟨a|a,h⟩ := hne
    · have := hA h; simp [rightTag] at this
    · exact ⟨a,mem_toRight.mpr h⟩
  have step (a) (ha : a ∈ A.toRight) (b) (hb : b ∈ X) (ht : Tch L (q a) (q b)) :
      b ∈ A.toRight := by
    rw [mem_toRight]
    by_contra h
    exact hc _ (mem_toRight.mp ha) _ (inr_mem_disjSum.mpr hb) h
      (Or.inr (fun hap => hap _ (mem_singleton_self _) _ (mem_singleton_self _) ht))
  have hq : A.toRight.image q = Z := by
    refine hz.1.2 _ (he ▸ image_mono q hsub) (ha.image _) ?_
    intro a h₁ b h₂ h₃ ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h₁
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (show b ∈ X.image q from he.symm ▸ h₂)
    exact h₃ (mem_image_of_mem _ (step _ ha _ hb ht))
  rintro (a|b) h
  · simp [rightTag] at h
  · have hb := inr_mem_disjSum.mp h
    obtain ⟨a,ha,he'⟩ := mem_image.mp (show q b ∈ A.toRight.image q by
      rw [hq,← he]; exact mem_image_of_mem _ hb)
    exact mem_toRight.mp (step a ha b hb (by rw [he']; exact tch_refl hl _))

def families (L : ℕ) (Z Y : Finset Blk) :=
  ((((polys (kids L (nb Z))).disjSum (kids L (nb Z))).powerset.filter
    (Conn (tch (Tch L) (cl (up (L := L)))))).filter (fun S => supp (cl (up (L := L))) S = Y))

lemma tags (ho : Odd L) (hz : IsPoly L 1 Z) :
    (index L Z).image leftTag ∪ (index L Z).image rightTag ⊆ families L Z Z := by
  intro S h
  rcases mem_union.mp h with h|h
  · obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hX,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (singleton_subset_iff.mpr (inl_mem_disjSum.mpr hX)),Step.conn_singleton ..⟩,
      (lSupp ..).trans he⟩
  · obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hX,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (disjSum_mono (empty_subset _) (mem_polys.mp hX).1),right_conn ho.pos hz he⟩,
      (rSupp ..).trans he⟩

lemma left_outside (ho : Odd L) (hz : IsPoly L 1 Z) {S : Finset Label} (hs : S ∈ families L Z Z)
    (hn : S ∉ (index L Z).image leftTag ∪ (index L Z).image rightTag) :
    S.toLeft.Nonempty ∧ S.card ≠ 1 := by
  have he := (mem_filter.mp hs).2
  have hl : S.toLeft.Nonempty := by
    by_contra h
    have hm : rightTag S.toRight = S := by
      rw [rightTag,← not_nonempty_iff_eq_empty.mp h,toLeft_disjSum_toRight]
    exact hn (mem_union_right _ (mem_image.mpr ⟨_,(mem_index ho hz).mpr
      ((rSupp ..).symm.trans (by rw [hm]; exact he)),hm⟩))
  refine ⟨hl,fun h => ?_⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  obtain ⟨X,hx⟩ := hl
  obtain rfl := mem_singleton.mp (mem_toLeft.mp hx)
  exact hn (mem_union_left _ (mem_image.mpr ⟨X,(mem_index ho hz).mpr
    ((lSupp ..).symm.trans he),rfl⟩))

lemma units_eq (ho : Odd L) (hz : IsPoly L 1 Z) :
    units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
  ext x
  rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
  exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩

lemma blocked (ho : Odd L) (hz : IsPoly L 1 Z) (w : Blk → ℂ) :
    Extraction.wt (blockedWeight L (kids L (nb Z)) w) Z = Extraction.wt w (kids L Z) := by
  have hm : ∀ x ∈ kids L Z, up (L := L) x ∈ Z := fun _ h => (mem_kids ho (i := 0) hz.2).mp h
  unfold Extraction.wt
  rw [← prod_fiberwise_of_maps_to hm]
  refine prod_congr rfl fun l hl => ?_
  unfold blockedWeight Extraction.wt
  refine prod_congr ?_ (fun _ _ => rfl)
  ext x
  rw [mem_filter,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
  exact ⟨fun h => ⟨h.2.symm ▸ hl,h.2⟩,fun h => ⟨self_nb _ h.1,h.2⟩⟩

variable (M : FluctuationLaw D) (ho : Odd L) (u : StepInput σ hσ) (φ : Field σ hσ Z)

def sumStep (z : ℂ) (Y : Finset Blk) :=
  fluctStep L M.P (kids L (nb Z)) (fineWeight ho ε D.cov u.g u.m φ)
    (fun X => K ho D u φ X z) (fun a => P ho D u φ a z) Y

def entry (S : Finset Label) (z : ℂ) :=
  wgt (up (L := L)) (Tch L) (kids L (nb Z)) (fun f : Sm → ℂ => ∫ ζ, f ζ ∂M.P)
    (fineWeight ho ε D.cov u.g u.m φ) (fun X => K ho D u φ X z) (fun a => P ho D u φ a z) S

def factor : Label → Sample := Sum.elim (K ho D u φ) (P ho D u φ)
def first : Label → Sm → ℂ := Sum.elim (fun _ => 0) (P₁ ho D u φ)
def next : Label → Sm → ℂ := Sum.elim (K₂ ho D u φ) (P₂ ho D u φ)

variable {M ho u φ}
variable (H : Params M) (u : StepInput σ hσ) (hg : 0 < u.g.re) (φ : Field σ hσ Z)
local notation "w" => fineWeight H.ho ε D.cov u.g u.m φ

include hg in
lemma factors (i : Label) :
    Expansion M.P (factor H.ho u φ (D := D) i) (first H.ho u φ (D := D) i)
      (next H.ho u φ (D := D) i) := by
  cases i
  · exact expansion_K H u hg φ _
  · exact expansion_P H u hg φ _

lemma entry_eq {S : Finset Label} (hc : Ok (Tch L) S) :
    entry M H.ho u φ S = fun z =>
      (∫ ζ, ∏ i ∈ S, factor H.ho u φ (D := D) i z ζ ∂M.P) *
        Extraction.wt w (units (up (L := L)) (kids L (nb Z))
          (supp (cl (up (L := L))) S) \ occ S) := by
  funext z
  simp only [entry,wgt,if_pos hc,Pi.mul_apply,prod_apply]
  refine congrArg (· * _) (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  dsimp only
  conv_rhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
  rw [prod_disjSum]; rfl

include hg in
/-- A single polynomial represents the entire fluctuation sum before extraction. -/
theorem sumStep_polynomial (Y : Finset Blk) :
    ∃ p : Polynomial ℂ, ∀ z, sumStep M H.ho u φ z Y = p.eval z := by
  have := M.probability
  have h (S : Finset Label) : ∃ p : Polynomial ℂ, ∀ z, entry M H.ho u φ S z = p.eval z := by
    by_cases hc : Ok (Tch L) S
    swap
    · exact ⟨0,fun z => by simp only [entry,wgt,if_neg hc,Polynomial.eval_zero]⟩
    obtain ⟨p,hp⟩ := (FinitePoly.prod S (fun i _ => (factors H u hg φ i).polynomial)).integral_polynomial
    let c := Extraction.wt w (units (up (L := L)) (kids L (nb Z))
      (supp (cl (up (L := L))) S) \ occ S)
    exact ⟨p * Polynomial.C c,fun z => by
      rw [entry_eq H u φ hc,Polynomial.eval_mul,Polynomial.eval_C]
      exact congrArg (· * c) (hp z)⟩
  choose p hp using h
  refine ⟨∑ S ∈ families L Z Y, p S,fun z => ?_⟩
  rw [Polynomial.eval_finsetSum]
  exact sum_congr rfl fun S _ => hp S z

include hg in
lemma entry_lead {S : Finset Label} (hn : S.Nonempty) :
    ∃ c, Lead (entry M H.ho u φ S) c ∧ (S.toLeft.Nonempty → S.card ≠ 1 → c = 0) := by
  have := M.probability
  by_cases hc : Ok (Tch L) S
  swap
  · unfold entry; simp only [wgt,if_neg hc]; exact ⟨0,Lead.zero,by simp⟩
  rw [entry_eq H u φ hc]
  let t := Extraction.wt w (units (up (L := L)) (kids L (nb Z))
    (supp (cl (up (L := L))) S) \ occ S)
  have h := card_pos.mpr hn
  by_cases h₁ : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h₁
    simp only [prod_singleton]
    exact ⟨_,(factors H u hg φ i).average.times (differentiableAt_const t),by simp⟩
  by_cases h₂ : S.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h₂
    simp only [prod_pair hij]
    refine ⟨_,((factors H u hg φ i).pair (factors H u hg φ j)).times
      (differentiableAt_const t),fun hl _ => ?_⟩
    obtain ⟨X,hX⟩ := hl
    rcases mem_insert.mp (mem_toLeft.mp hX) with rfl|he
    · simp [first]
    · obtain rfl := mem_singleton.mp he; simp [first]
  have hh := Expansion.many S (by omega) fun i _ => factors H u hg φ i
  exact ⟨_,hh.times (differentiableAt_const t),by simp⟩

include hg in
lemma any_step (Y : Finset Blk) : ∃ c, Lead (fun z => sumStep M H.ho u φ z Y) c := by
  have h (S) (hs : S ∈ families L Z Y) := entry_lead H u hg φ
    (S := S) (mem_filter.mp (mem_filter.mp hs).1).2.1
  choose! b hb _ using h
  exact ⟨_,Lead.sum _ hb⟩

lemma complete_weight (hz : IsPoly L 1 Z) (he : X.image (up (L := L)) = Z) (c : ℂ) :
    Extraction.wt w X * c * Extraction.wt w (kids L Z \ X) =
      Extraction.wt w (kids L Z) * c := by
  have hs : X ⊆ kids L Z := fun _ h => (mem_kids H.ho (i := 0) hz.2).mpr
    (he ▸ mem_image_of_mem _ h)
  unfold Extraction.wt
  rw [mul_right_comm,← prod_union disjoint_sdiff_self_right,union_sdiff_of_subset hs]

include hg in
lemma left_entry (hz : IsPoly L 1 Z) (he : X.image (up (L := L)) = Z) :
    Lead (entry M H.ho u φ (leftTag X)) (Extraction.wt w (kids L Z) * oldPart D u φ X) := by
  have := M.probability
  have hc : Ok (Tch L) (leftTag X) := by
    rw [Ok,lLeft,lRight]
    exact ⟨fun _ ha _ hb hn => (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim,
      disjoint_empty_left _⟩
  have h := (expansion_K H u hg φ X).average.times
    (differentiableAt_const (Extraction.wt w (kids L Z \ X)))
  rw [avg_K H u φ hz he,complete_weight H u φ hz he] at h
  unfold entry
  simp only [wgt,if_pos hc,lLeft,lRight,lSupp,lOcc,he,units_eq H.ho hz,prod_empty,prod_singleton,mul_one]
  exact h

include hg in
lemma right_entry (hz : IsPoly L 1 Z) (he : X.image (up (L := L)) = Z) :
    Lead (entry M H.ho u φ (rightTag X)) (Extraction.wt w (kids L Z) * newPart D u φ X) := by
  have hc : Ok (Tch L) (rightTag X) := by simp [Ok,PW,U]
  have h := (avg_right H u hg φ hz he).times
    (differentiableAt_const (Extraction.wt w (kids L Z \ X)))
  rw [complete_weight H u φ hz he] at h
  unfold entry
  simp only [wgt,if_pos hc,rLeft,rRight,rSupp,rOcc,he,units_eq H.ho hz,prod_empty,one_mul,prod_apply]
  exact h

include hg in
theorem fluct_lead (hz : IsPoly L 1 Z) :
    Lead (fun z => sumStep M H.ho u φ z Z)
      (Extraction.wt w (kids L Z) *
        ((∑ X ∈ index L Z, oldPart D u φ X) + (∑ X ∈ index L Z, newPart D u φ X))) := by
  let b (S : Finset Label) := Extraction.wt w (kids L Z) *
    (if S.toLeft = ∅ then newPart D u φ (occ S) else oldPart D u φ (occ S))
  let I := index L Z
  have hd : Disjoint (I.image leftTag) (I.image rightTag) := by
    refine disjoint_left.mpr fun S hs ht => ?_
    obtain ⟨X,_,rfl⟩ := mem_image.mp hs
    obtain ⟨Y,_,h⟩ := mem_image.mp ht
    have := congrArg Finset.toLeft h
    simp at this
  have he : (∑ S ∈ I.image leftTag ∪ I.image rightTag, b S) =
      Extraction.wt w (kids L Z) *
        ((∑ X ∈ I, oldPart D u φ X) + (∑ X ∈ I, newPart D u φ X)) := by
    rw [sum_union hd,sum_image (fun _ _ _ _ h => by simpa using congrArg occ h),
      sum_image (fun _ _ _ _ h => by simpa using congrArg occ h),mul_add,mul_sum,mul_sum]
    simp [b]
  rw [← he]
  refine Lead.sum_subset (tags H.ho hz) (F := entry M H.ho u φ) ?_ ?_
  · intro S hs
    rcases mem_union.mp hs with h|h
    · obtain ⟨X,hx,rfl⟩ := mem_image.mp h
      simpa [b] using left_entry H u hg φ hz ((mem_index H.ho hz).mp hx)
    · obtain ⟨X,hx,rfl⟩ := mem_image.mp h
      simpa [b] using right_entry H u hg φ hz ((mem_index H.ho hz).mp hx)
  · intro S hs hn
    obtain ⟨hl,hc⟩ := left_outside H.ho hz hs hn
    obtain ⟨c,h,he'⟩ := entry_lead H u hg φ (S := S) (mem_filter.mp (mem_filter.mp hs).1).2.1
    rwa [he' hl hc] at h

end
end ConformalPhi4.BMS.Order.Interpolation.Quad
