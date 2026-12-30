import ConformalPhi4.Point.ManyStep

/-! 真实有限环面上从任意层起步的多标记递推。
每次积分用分割展开，所有后续积分保持可积。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Point.Labels
set_option maxHeartbeats 3000000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m κ : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι}
  {q k : ℕ}

omit [NeZero a] in
lemma controlled_coeff (f : Finset ι → Activities a) (hf : ∀ t ⊆ s, Controlled κ (f t)) :
    Controlled κ (Point.Labels.coeff f s) := by
  induction s using Finset.induction_on generalizing f with
  | empty => rw [coeff_empty]; exact hf ∅ subset_rfl
  | @insert i s hi ih =>
    rw [coeff_insert _ hi]
    apply ih
    exact fun t ht => (hf _ (insert_subset_insert i ht)).sub (hf _ (ht.trans (subset_insert ..)))

variable (ha : 29 ≤ a) (h : A.Critical g m)
  (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)

include ha h H he in
theorem group_controlled (n : ℕ) {w : ι → Activities (a*P.L)}
    (hw : ∀ i ∈ s, Controlled (2*P.κ) (w i)) :
    Controlled P.κ (torusGroup a A g m n w s) := by
  let f := fun (t : Finset ι) X φ => (actual a A g m n φ).output (lawAt A a)
    (corners (noiseK a A g m n φ) (fun i => inNoise (L := P.L) ε φ (w i)) t) X
  have hh (t) (ht : t ⊆ s) : Controlled P.κ (f t) :=
    (many_input ha h H he (s := t) (fun i hi => hw i (ht hi)) n).output
      ha h n H he (sourceCost_moments A a (j := 0) (located_zero ∅).1)
  have eq : torusGroup a A g m n w s = Point.Labels.coeff f s := by
    funext X φ
    simp only [torusGroup,Point.Labels.mixed,Point.Labels.coeff,Finset.sum_apply,Pi.smul_apply,f]
  rw [eq]
  exact controlled_coeff _ hh

omit [NeZero P.L] in
theorem Route.finset {f : ι → Sm → ℂ} {z : ι → ℂ}
    (h : ∀ i ∈ s, Route A q k (f i) (z i)) :
    Route A q k (fun φ => ∑ i ∈ s, f i φ) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    clear h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Route]
      refine ⟨fun φ hp => integrable_zero _ _ _,ih.congr ?_⟩
      intro φ _
      simp [integrate]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

def Usable {a : ℕ} (κ : ℝ) (w : ι → Activities a) (s : Finset ι) : Prop :=
  ∀ i ∈ s, Controlled κ (w i) ∧ ∃ x, At x (w i)

variable {w : ι → Activities (a*P.L)}
include ha h H he in
theorem Usable.group (hw : Usable (2*P.κ) w s) (n : ℕ)
    {Q : Finset (Finset ι)} (hQ : Q ∈ parts s) :
    Usable (2*P.κ) (torusGroup a A g m n w) Q := by
  intro t ht
  obtain ⟨⟨i,hi⟩,hs⟩ := piece_subset hQ ht
  obtain ⟨x,hx⟩ := (hw i (hs hi)).2
  exact ⟨(group_controlled ha h H he n (fun j hj => (hw j (hs hj)).1)).mono
    (by linarith [P.κp]),parent a P.L x,torusGroup_at A g m n hi hx⟩

include ha h H he in
theorem Usable.single (hw : Usable (2*P.κ) w s) (n : ℕ) :
    Usable (2*P.κ) (fun i => torusOne a A g m n 0 (w i)) s := by
  intro i hi
  have hh := hw.group ha h H he n (singles_mem s) {i} (mem_image_of_mem _ hi)
  rwa [torusGroup_single] at hh

def manyRun (A : D.Dynamics P ε) (g m : ℝ) (q k n : ℕ)
    (w : ι → Activities (sideAt P.L q k)) (s : Finset ι) :=
  run A q k (densityMany (sideAt P.L q k) A g m n w s)

variable (hq : 29 ≤ q+3)

include h H he hq in
theorem route_many (k n : ℕ) {w : ι → Activities (sideAt P.L q k)}
    (hw : Usable (2*P.κ) w s) :
    Route A q k (densityMany (sideAt P.L q k) A g m n w s) (manyRun A g m q k n w s) := by
  induction k generalizing ι n with
  | zero => rfl
  | succ k ih =>
    let a := sideAt P.L q k
    have ha : 29 ≤ a := hq.trans (sideAt_ge P.odd.pos q k)
    change ι → Activities (a*P.L) at w
    have hm {φ : Sm} (hp : φ ∈ periodicSet a) := densityMany_step ha h H he (w := w) (s := s)
      (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2) n hp
    have hl := ih (n+1) (hw.single ha h H he n)
    have hs (Q) (hQ : Q ∈ (parts s).erase (singles s)) :=
      ih (n+1) (hw.group ha h H he n (mem_erase.mp hQ).2)
    have hu := (hl.add (Route.finset hs)).advance (vacuum a A g m n)
      (G := densityMany (a*P.L) A g m n w s) (fun _ hp => (hm hp).1) (fun _ hp => (hm hp).2)
    have doneRoute {V : Sm → ℂ} {c : ℂ} (hV : Route A q (k+1) V c) :
        Route A q (k+1) V (run A q (k+1) V) := hV.value.symm ▸ hV
    exact doneRoute hu

include h H he hq in
theorem manyRun_step (k n : ℕ) {w : ι → Activities (sideAt P.L q (k+1))}
    (hw : Usable (2*P.κ) w s) :
    let a := sideAt P.L q k
    manyRun A g m q (k+1) n w s = vacuum a A g m n *
      (manyRun A g m q k (n+1) (fun i => torusOne a A g m n 0 (w i)) s +
       ∑ Q ∈ (parts s).erase (singles s),
         manyRun A g m q k (n+1) (torusGroup a A g m n w) Q) := by
  intro a
  have ha : 29 ≤ a := hq.trans (sideAt_ge P.odd.pos q k)
  change ι → Activities (a*P.L) at w
  have hm {φ : Sm} (hp : φ ∈ periodicSet a) := densityMany_step ha h H he (w := w) (s := s)
    (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2) n hp
  have hl := route_many h H he hq k (n+1) (hw.single ha h H he n)
  have hs (Q) (hQ : Q ∈ (parts s).erase (singles s)) :=
    route_many h H he hq k (n+1) (hw.group ha h H he n (mem_erase.mp hQ).2)
  exact ((hl.add (Route.finset hs)).advance (vacuum a A g m n)
    (G := densityMany (a*P.L) A g m n w s) (fun _ hp => (hm hp).1) (fun _ hp => (hm hp).2)).value

end
end ConformalPhi4.Volume
