import ConformalQFT.WightmanMotion

/-! Transport for a local homomorphism. The target group need not have
a topology. The solution on a path is determined by the rule for an
increment in a neighborhood of each parameter, including both endpoints. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime
namespace Transport
noncomputable section
set_option maxHeartbeats 850000
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group K]
    {L : G → K} {P : Time → G}

def LocalLaw (L : G → K) := ∀ᶠ z : G × G in 𝓝 (1,1), L (z.1*z.2) = L z.1 * L z.2

omit [IsTopologicalGroup G] in
lemma LocalLaw.one (h : LocalLaw L) : L 1 = 1 := by
  have he : L (1*1) = L 1 * L 1 := h.self_of_nhds
  rw [mul_one] at he
  exact mul_left_cancel ((mul_one _).trans he).symm

lemma nearby (hP : Continuous P) (t : Time) : Tendsto (fun s => P s / P t) (𝓝 t) (𝓝 1) := by
  simpa using (hP.tendsto t).div_const (P t)

omit [IsTopologicalGroup G] in
lemma rectangle (h : LocalLaw L) : ∃ U ∈ 𝓝 (1 : G), ∀ a ∈ U, ∀ b ∈ U, L (a*b) = L a * L b := by
  unfold LocalLaw at h
  rw [nhds_prod_eq] at h
  obtain ⟨A,ha,B,hb,hs⟩ := mem_prod_iff.mp h
  exact ⟨A ∩ B,inter_mem ha hb,fun x hx y hy => @hs (x,y) ⟨hx.1,hy.2⟩⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
def Follows (L : G → K) (P : Time → G) (F : Time → K) :=
  ∀ t, ∀ᶠ s in 𝓝 t, F s = L (P s / P t) * F t

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma unique {F F' : Time → K} (h : Follows L P F) (h' : Follows L P F')
    (he : F 0 = F' 0) : F = F' := by
  have hc : IsLocallyConstant (fun t => F t = F' t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    filter_upwards [h t,h' t] with s hs hs'
    simp only [hs,hs',mul_right_inj]
  exact funext fun t => (show (F t = F' t) = (F 0 = F' 0) from
    hc.apply_eq_of_preconnectedSpace t 0).mpr he

private def Through (L : G → K) (P : Time → G) (a : Time) :=
  ∃ F : Time → K, F 0 = 1 ∧ ∀ t ≤ a, ∀ᶠ s in 𝓝 t, s ≤ a → F s = L (P s / P t) * F t

private lemma step (hP : Continuous P) {a b : Time}
    (h : Through L P a) {U : Set G} (hU : U ∈ 𝓝 1)
    (hl : ∀ A ∈ U, ∀ B ∈ U, L (A*B) = L A * L B)
    (hs : ∀ t ∈ Icc a b, P t / P a ∈ U) (h1 : L 1 = 1) : Through L P b := by
  obtain ⟨F,h0,hF⟩ := h
  let H (t : Time) := if t ≤ a then F t else L (P t / P a) * F a
  have hleft (t : Time) (ht : t ≤ a) : H t = F t := if_pos ht
  have hright (t : Time) (ht : a ≤ t) : H t = L (P t / P a) * F a := by
    rcases ht.eq_or_lt with he|he
    · subst t
      rw [hleft _ le_rfl,div_self',h1,one_mul]
    exact if_neg he.not_ge
  refine ⟨H,(hleft 0 (unitInterval.nonneg a)).trans h0, fun t ht => ?_⟩
  rcases lt_trichotomy t a with hta|rfl|hta
  · filter_upwards [gt_mem_nhds hta,hF t hta.le] with s hs he
    intro _
    have hs' := (show s < a from hs).le
    rw [hleft _ hs',hleft _ hta.le,he hs']
  · filter_upwards [hF t le_rfl] with s he
    intro _
    rw [hleft _ le_rfl]
    rcases le_total s t with hs|hs
    · rw [hleft _ hs,he hs]
    exact hright s hs
  · have hu := hs t ⟨hta.le,ht⟩
    filter_upwards [lt_mem_nhds hta,(nearby hP t).eventually hU] with s hs he
    intro _
    rw [hright _ (show a < s from hs).le,hright _ hta.le,← mul_assoc,
      ← hl _ he _ hu, div_mul_div_cancel]

lemma exists_solution (hl : LocalLaw L) (hP : Continuous P) :
    ∃ F : Time → K, F 0 = 1 ∧ Follows L P F := by
  obtain ⟨U,hU,hL⟩ := rectangle hl
  have hc (t : Time) : ∃ V : Set Time, IsOpen V ∧ t ∈ V ∧ ∀ x ∈ V, ∀ y ∈ V, P x / P y ∈ U := by
    have hh : Continuous (fun z : Time × Time => P z.1 / P z.2) :=
      (hP.comp continuous_fst).div' (hP.comp continuous_snd)
    have hm : {z : Time × Time | P z.1 / P z.2 ∈ U} ∈ 𝓝 (t,t) :=
      (hh.tendsto (t,t)) (by simpa using hU)
    rw [nhds_prod_eq] at hm
    obtain ⟨A,hA,B,hB,hs⟩ := mem_prod_iff.mp hm
    obtain ⟨V,hV,ho,ht⟩ := mem_nhds_iff.mp (inter_mem hA hB)
    exact ⟨V,ho,ht,fun x hx y hy => @hs (x,y) ⟨(hV hx).1,(hV hy).2⟩⟩
  choose V ho hv hsub using hc
  obtain ⟨t,h0,hm,⟨N,hN⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun s _ => Set.mem_iUnion.mpr ⟨s,hv s⟩)
  have h (k : ℕ) : Through L P (t k) := by
    induction k with
    | zero =>
      rw [h0]
      refine ⟨fun _ => 1,rfl,fun u hu => Eventually.of_forall fun s hs => ?_⟩
      rw [le_antisymm hu (unitInterval.nonneg _),le_antisymm hs (unitInterval.nonneg _),
        div_self',hl.one,one_mul]
    | succ k ih =>
      obtain ⟨i,hi⟩ := ht k
      have hk := hm (Nat.le_succ k)
      exact step hP ih hU hL (fun u hu => hsub i u (hi hu) _ (hi ⟨le_rfl,hk⟩)) hl.one
  have hh := h N
  rw [hN N le_rfl] at hh
  obtain ⟨F,hf,hF⟩ := hh
  exact ⟨F,hf,fun u => (hF u (unitInterval.le_one u)).mono fun s h => h (unitInterval.le_one s)⟩

end
end Transport
end ConformalQFT.Spacetime
