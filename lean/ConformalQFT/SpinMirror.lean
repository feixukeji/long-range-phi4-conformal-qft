import ConformalQFT.SpinSplit
import ConformalQFT.WeakPositive
import ConformalQFT.KineticRP

/-! Reflection through the central lattice plane preserves a free cube,
including its boundary. The central layer can have arbitrary values. -/
open MeasureTheory Set Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ConformalQFT.Lattice
open Griffiths
noncomputable section
set_option maxHeartbeats 1250000

@[simp] lemma mirror_time (z : Site) : mirror z 0 = -z 0 := if_pos rfl

lemma mirror_fixed {z : Site} (h : z 0 = 0) : mirror z = z := by
  funext i
  by_cases hi : i = 0 <;> simp [hi,h,mirror]

lemma mirror_sub (x y : Site) : mirror (x - y) = mirror x - mirror y := by
  funext i
  simp only [mirror, Pi.sub_apply]
  split <;> abel

lemma mirror_pair (s : ℝ) (x y : Site) :
    coupling s (mirror x - mirror y) = coupling s (x-y) := by
  rw [← mirror_sub,mirror_coupling]

lemma mirror_embed (z : Site) : Plane.time.θ (embed z) = embed (mirror z) := by
  ext i
  rw [Plane.theta_apply]
  by_cases hi : i = 0
  · subst i
    simp [Plane.time,embed,EuclideanSpace.inner_single_left]
    ring
  · simp [Plane.time,embed,mirror,hi]

lemma mirror_cube (n : ℕ) (z : Site) : mirror z ∈ cube n ↔ z ∈ cube n := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  by_cases hi : i = 0
  · subst i; rw [mirror_time]; omega
  · simp [mirror,hi]

namespace SpinSplit

abbrev Center (E : Finset Site) := {x : E // x.val 0 = 0}
abbrev PlusSide (E : Finset Site) := {x : E // 0 < x.val 0}

variable {E : Finset Site}
    (hE : ∀ z : Site, mirror z ∈ E ↔ z ∈ E)

def reflectSite (x : E) : E := ⟨mirror x.val,(hE _).mpr x.property⟩

def sites : Center E ⊕ (PlusSide E ⊕ PlusSide E) → E :=
  Sum.elim Subtype.val (Sum.elim (fun x => reflectSite hE x.val) Subtype.val)

lemma sites_bijective : Function.Bijective (sites hE) := by
  constructor
  · rintro (i | (i|i)) (j | (j|j)) h <;> try exact congrArg _ (Subtype.ext h)
    all_goals
      have ht := congrArg (fun x : E => x.val 0) h
      simp only [sites,Sum.elim_inl,Sum.elim_inr,reflectSite,mirror_time] at ht
      have hi := i.property
      have hj := j.property
      try omega
    exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext (Subtype.ext
      (mirror_involutive.injective (congrArg Subtype.val h)))))
    exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext h))
  · intro x
    rcases lt_trichotomy (x.val 0) 0 with hn|hz|hp
    · have ht : 0 < (reflectSite hE x).val 0 := by
        change 0 < mirror x.val 0
        rw [mirror_time]; omega
      exact ⟨.inr (.inl ⟨reflectSite hE x,ht⟩),Subtype.ext (mirror_involutive _)⟩
    · exact ⟨.inl ⟨x,hz⟩,rfl⟩
    · exact ⟨.inr (.inr ⟨x,hp⟩),rfl⟩

def halves : Center E ⊕ (PlusSide E ⊕ PlusSide E) ≃ E :=
  Equiv.ofBijective (sites hE) (sites_bijective hE)

def extend (y : PlusSide E → ℝ) (z : Site) :=
  if h : z ∈ E ∧ 0 < z 0 then y ⟨⟨z,h.1⟩,h.2⟩ else 0

lemma continuous_extend : Continuous (extend (E := E)) := by
  refine continuous_pi fun z => ?_
  by_cases hz : z ∈ E ∧ 0 < z 0
  · simp only [extend,dif_pos hz]; exact continuous_apply _
  · simp only [extend,dif_neg hz]; exact continuous_const

lemma separated_product (F : Spin → ℂ) (hf : OnPositive F)
    (z : Triple (Center E) (PlusSide E)) :
    let σ := replace E 0 (combine (halves hE) z)
    conj (F (σ ∘ mirror)) * F σ = conj (F (extend z.2.1)) * F (extend z.2.2) := by
  intro σ
  have he (x : Site) (hx : 0 < x 0) :
      σ (mirror x) = extend z.2.1 x ∧ σ x = extend z.2.2 x := by
    by_cases hm : x ∈ E
    · let i : PlusSide E := ⟨⟨x,hm⟩,hx⟩
      simp only [σ,replace,dif_pos hm,dif_pos ((hE x).mpr hm),extend,dif_pos (And.intro hm hx)]
      exact ⟨combine_neg (halves hE) z i,combine_pos (halves hE) z i⟩
    · simp [σ,replace,extend,hE,hm]
  rw [hf (σ ∘ mirror) (extend z.2.1) (fun x hx => (he x hx).1),
    hf σ (extend z.2.2) (fun x hx => (he x hx).2)]

theorem finite_positive {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ)
    (hE : ∀ z : Site, mirror z ∈ E ↔ z ∈ E) : SpinPositive mirror (finiteLaw s g m 0 E) := by
  intro F hf ho _ _
  let e := halves hE
  let U (σ : Spin) := conj (F (σ ∘ mirror)) * F σ
  have hu : Measurable U :=
    ((Complex.continuous_conj.comp (hf.comp (continuous_pi fun _ => continuous_apply _))).mul
      hf).measurable
  refine integral e s g m ?_ ?_ ?_ ?_ ?_ (F ∘ extend) (hf.comp continuous_extend)
    U hu (separated_product hE F ho)
  · intro i j
    have h := mirror_pair s i.val.val j.val.val
    rw [mirror_fixed i.property] at h
    exact congrArg (· / 2) h
  · intro i j
    have h := mirror_pair s i.val.val j.val.val
    rw [mirror_fixed j.property] at h
    exact congrArg (· / 2) h
  · intro i j
    exact congrArg (· / 2) (mirror_pair s i.val.val j.val.val)
  · intro i j
    change coupling s (mirror i.val.val - j.val.val) = coupling s (mirror j.val.val - i.val.val)
    rw [← mirror_coupling,mirror_sub,mirror_involutive,← coupling_even,neg_sub]
  · exact mirror_positive hs (fun i : PlusSide E => i.val.val) fun i => i.property

end SpinSplit

theorem Free.positive {s g m : ℝ} {π : State} (hf : Free s g m π)
    (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) : SpinPositive mirror π :=
  StateLimit.positive hf (Eventually.of_forall fun n => law_probability hs hg m 0 (cube n))
    (Eventually.of_forall fun n => SpinSplit.finite_positive hs g m (mirror_cube n))

end
end ConformalQFT.Lattice
