import ConformalPhi4.Volume.Restriction
import ConformalPhi4.Volume.Pinned

/-! Width is only needed for constructing lifts. Once all contact edges lift,
a nonzero shell image forces a true contact and therefore has zero index.
The same observation can be applied to each edge of the child graph. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS ConformalPhi4.Lattice Cluster Polymer Classical

variable {a L : ℕ} {X : Finset (Site a)} {f : Site a → Grid}

lemma Lift.mono (h : Lift X f) {Y : Finset (Site a)} (hs : Y ⊆ X) : Lift Y f :=
  ⟨fun _ hx => h.sectionOn _ (hs hx),fun _ hx _ hy => h.edges _ (hs hx) _ (hs hy)⟩

lemma Lift.edge_narrow (h : Lift X f) (ha : 3 ≤ a) {x y : Site a}
    (hx : x ∈ X) (hy : y ∈ X) (ht : Adj x y) : Narrow {x,y} f := by
  intro u hu v hv i
  have hb := h.edges _ hx _ hy ht i
  have hb' := touch_symm (h.edges _ hx _ hy ht) i
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> (try simp only [sub_self,abs_zero]) <;> omega

theorem Lift.children [NeZero a] [NeZero L] (h : Lift X f) (ha : 3 ≤ a)
    (ho : Odd L) (hL : 1 < L) : Lift (Volume.children L X) (childLift L f) := by
  refine ⟨fun _ hx => child_section h hx,?_⟩
  intro x hx y hy ht
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hb := h.edge_narrow ha hx' hy' (parent_adj hL ht)
  have hs : {parent a L x,parent a L y} ⊆ X :=
    insert_subset hx' (singleton_subset_iff.mpr hy')
  have hl := (lift_children ho (h.mono hs) hb).1
  exact hl.edges x (by simp [Volume.children]) y (by simp [Volume.children]) ht

theorem Lift.recenter (h : Lift X f) {b : Grid} (hx : reduce a b ∈ X) :
    ∃ g, Lift X g ∧ g (reduce a b) = b := by
  let g := fun x => f x - f (reduce a b) + b
  refine ⟨g,⟨?_,?_⟩,by simp [g]⟩
  · intro x hy
    have he : reduce a (g x) = reduce a (f x) - reduce a (f (reduce a b)) + reduce a b := by
      funext i; simp [reduce,g]
    rw [he,h.sectionOn x hy,h.sectionOn _ hx,sub_add_cancel]
  · intro x hx y hy ht i
    simp only [g,Pi.add_apply,Pi.sub_apply,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact h.edges _ hx _ hy ht i

theorem Lift.pinned (ha : 3 ≤ a) (h : Lift X f) (hc : Conn Adj X)
    {b : Grid} (hx : reduce a b ∈ X) (he : f (reduce a b) = b) (hs : X.card < a)
    (i : ℕ) : X.image (block i ∘ f) = lifted i b X := by
  obtain ⟨hg,_,hg'⟩ := rooted_spec hx hs
  exact image_congr fun _ hu => congrArg (block i) (h.unique ha hg hc hx (he.trans hg'.symm) hu)

variable {D : DCutoff} {γ : Measure Sm} {Δ : ℝ}

theorem Lift.covariance (h : Lift X f) (ha : 3 ≤ a) (hL : 1 ≤ L)
    (law : ShellLaw D Δ a L γ) {x y : R3}
    (hx : x ∈ liftedRegion L X f) (hy : y ∈ liftedRegion L X f) :
    (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ) = D.P Δ (L:ℝ)⁻¹ 1 (x-y) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  by_cases ht : Adj u v
  · exact shell_local ha hL law hx hy (fun i =>
      (h.edges _ hu _ hv ht i).trans (by omega))
  have hap : Apart Adj {u} {v} := by simpa [Apart] using ht
  have hx' : x ∈ region L ({u} : Finset (Site a)) :=
    ⟨f u,by rw [h.sectionOn _ hu]; simp,hx⟩
  have hy' : y ∈ region L ({v} : Finset (Site a)) :=
    ⟨f v,by rw [h.sectionOn _ hv]; simp,hy⟩
  rw [shell_zero ha hL law hap hx' hy']
  symm
  by_contra hn
  have hh : D.P Δ (L:ℝ)⁻¹ 1 (x-y + DCutoff.shift ((a:ℝ)*L) 0) ≠ 0 := by
    have hz : DCutoff.shift ((a:ℝ)*L) 0 = 0 := by ext; simp [DCutoff.shift]
    rwa [hz,add_zero]
  exact ht ((h.adj_iff hu hv).mpr (fun i => by simpa using contact_of_image hL hx hy hh i))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

theorem Lift.law (h : Lift X f) (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ) :
    γ.map (observe (liftedRegion P.L X f)) = A.J.M.P.map (observe (liftedRegion P.L X f)) := by
  refine observe_eq hg.2.1 (A.J.M.gaussian.comp_right (WithLp.ofLp : R3 → E3))
    (fun x _ => hg.2.2.1 x) (fun x _ => A.J.M.centered _) ?_
  intro x hx y hy
  rw [h.covariance ha P.odd.pos hg hx hy]
  symm
  exact (A.J.M.covariance (WithLp.ofLp x) (WithLp.ofLp y)).trans (by rw [A.gamma]; rfl)

theorem Lift.integral (h : Lift X f) (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ)
    {G : Sm → ℂ} (hm : Measurable[MeasurableSpace.comap
      (observe (liftedRegion P.L X f)) inferInstance] G) :
    (∫ ζ, G ζ ∂γ) = ∫ ζ, G ζ ∂A.J.M.P := by
  obtain ⟨F,hF,rfl⟩ := hm.exists_eq_measurable_comp
  simp only [Function.comp_apply]
  rw [← integral_map (measurable_observe _).aemeasurable hF.aestronglyMeasurable,
    h.law A ha hg,integral_map (measurable_observe _).aemeasurable hF.aestronglyMeasurable]

end
end ConformalPhi4.Volume
