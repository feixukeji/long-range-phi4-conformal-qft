import ConformalQFT.SpinUniquenessDiagram

/-! Inserting bonds entirely inside one block. Outside colors can be
transported unchanged. Fusing the block preserves the branch event and
loses at most one independent bit per old incident edge. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000

variable {V Y W : Type} {e : Y → Bond V} {f : W → Bond V}
  {P : Wiring (Ends e)} {Q : Wiring (Ends f)} {B : Set V}

def touches (B : Set V) (z : Bond V) := z.1 ∈ B ∨ ∃ v ∈ B, z.2 = some v
def incident [Fintype Y] (B : Set V) (e : Y → Bond V) :=
  Finset.univ.filter fun y => touches B (e y)

lemma touches_end (v : V) (hv : v ∈ B) (p : Ends e v) : touches B (e p.val.1) := by
  have h := p.property
  rw [endMap,endAt] at h
  split at h
  · exact Or.inl ((Option.some.inj h).symm ▸ hv)
  · exact Or.inr ⟨v,hv,h⟩

lemma inside_end {y : Y} (h : inside e B y) {v : V} {d : Bit}
    (he : endAt (e y) d = some v) : v ∈ B := by
  obtain ⟨h1,w,hw,h2⟩ := h
  rw [endAt] at he
  split at he
  · exact Option.some.inj he ▸ h1
  · rw [h2] at he
    exact Option.some.inj he ▸ hw

def restrictEnds (l : Y ↪ W) (h : ∀ y, f (l y) = e y) (v : V) (p : Ends e v) :
    Ends f v := ⟨(l p.val.1,p.val.2), by
      change endAt (f (l p.val.1)) p.val.2 = some v
      rw [h]; exact p.property⟩

lemma restrict_inj (l : Y ↪ W) (h : ∀ y, f (l y) = e y) (v : V) :
    Function.Injective (restrictEnds l h v) := by
  intro p q he
  exact Subtype.ext (Prod.ext (l.injective (congrArg (fun z => z.val.1) he))
    (congrArg (fun z => z.val.2) he))

lemma outside_surj (l : Y ↪ W) (h : ∀ y, f (l y) = e y)
    (hs : ∀ y, y ∉ range l → inside f B y) (v : V) (hv : v ∉ B) :
    Function.Surjective (restrictEnds l h v) := by
  rintro ⟨⟨w,d⟩,hd⟩
  have hw : w ∈ range l := by
    by_contra hn
    exact hv (inside_end (hs w hn) (d := d) hd)
  obtain ⟨y,rfl⟩ := hw
  refine ⟨⟨(y,d),?_⟩,rfl⟩
  change endAt (e y) d = some v
  rw [← h]
  exact hd

def extendsOutside (l : Y ↪ W) (h : ∀ y, f (l y) = e y) (B : Set V)
    (P : Wiring (Ends e)) (Q : Wiring (Ends f)) :=
  ∀ v ∉ B, ∀ p q, (Q v).r (restrictEnds l h v p) (restrictEnds l h v q) ↔ (P v).r p q

lemma restrict_outside (l : Y ↪ W) (h : ∀ y, f (l y) = e y)
    (hs : ∀ y, y ∉ range l → inside f B y)
    (hp : extendsOutside l h B P Q) (u : W → Bit) :
    u ∈ wire Q Bᶜ ↔ (u ∘ l) ∈ wire P Bᶜ := by
  constructor
  · exact fun hu v hv p q hpq => hu v hv _ _ ((hp v hv p q).mpr hpq)
  intro hu v hv p q hpq
  obtain ⟨p,rfl⟩ := outside_surj l h hs v hv p
  obtain ⟨q,rfl⟩ := outside_surj l h hs v hv q
  exact hu v hv p q ((hp v hv _ _).mp hpq)

lemma restrict_full (l : Y ↪ W) (h : ∀ y, f (l y) = e y)
    (hp : extendsOutside l h B P Q) (hq : ∀ v ∈ B, Q v = ⊤)
    {u : W → Bit} (hu : u ∈ wire Q univ) :
    (u ∘ l) ∈ wire P univ := by
  intro v _ p q hpq
  apply hu v (mem_univ _) (restrictEnds l h v p) (restrictEnds l h v q)
  by_cases hv : v ∈ B
  · rw [hq _ hv]; trivial
  · exact (hp v hv p q).mpr hpq

variable [Fintype Y] [Fintype W]

lemma terminal_map (l : Y ↪ W) (h : ∀ y, f (l y) = e y)
    (hs : ∀ y, y ∉ range l → inside f B y) :
    terminals f = (terminals e).map l := by
  ext w
  by_cases hw : w ∈ range l
  · obtain ⟨y,rfl⟩ := hw
    rw [Finset.mem_map',terminals,terminals,Finset.mem_filter,Finset.mem_filter,h]
    simp
  · obtain ⟨_,v,_,hv⟩ := hs w hw
    have hn : w ∉ (terminals e).map l := fun hm =>
      hw (let ⟨y,_,hy⟩ := Finset.mem_map.mp hm; ⟨y,hy⟩)
    simp [hn,show w ∉ terminals f by simp [terminals,hv]]

lemma fork_insert (l : Y ↪ W) (h : ∀ y, f (l y) = e y)
    (hs : ∀ y, y ∉ range l → inside f B y) (hp : extendsOutside l h B P Q)
    (hq : ∀ v ∈ B, Q v = ⊤) (hf : fork P B) : fork Q B := by
  let add (u : Y → Bit) := Function.extend l u 0
  have he (u : Y → Bit) : add u ∘ l = u := funext fun i => l.injective.extend_apply _ _ _
  have ht (u : Y → Bit) : oddAt (terminals f) (add u) = oddAt (terminals e) u := by
    rw [oddAt,terminal_map l h hs,Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => congrFun (he u) i
  have ha (u) (hu : u ∈ wire P Bᶜ) : add u ∈ wire Q Bᶜ := by
    rwa [restrict_outside l h hs hp,he]
  obtain ⟨u,hu,v,hv,ho,ho',hn⟩ := hf
  refine ⟨add u,ha _ hu,add v,ha _ hv,(ht _).trans ho,(ht _).trans ho',?_⟩
  rintro ⟨z,hz,h⟩
  refine hn ⟨z ∘ l,restrict_full l ‹∀ y, f (l y) = e y› hp hq hz,fun i hi => ?_⟩
  have hc := h (l i) (by rw [terminal_map l ‹∀ y, f (l y) = e y› hs]; exact Finset.mem_map_of_mem _ hi)
  rw [Pi.add_apply,← congrFun (he u) i,← congrFun (he v) i]
  exact hc

variable [DecidableEq Y] [DecidableEq W]

lemma mult_insert (l : Y ↪ W) (h : ∀ y, f (l y) = e y)
    (hs : ∀ y, y ∉ range l → inside f B y) (hp : extendsOutside l h B P Q) :
    mult P ≤ 2 ^ (incident B e).card * mult Q := by
  let T := incident B e
  let R (u : Y → Bit) (y : T) := u y.val
  let S := colors (wire P univ)
  let F (r : T → Bit) := S.filter fun u => R u = r
  have hl (r : T → Bit) : (F r).card ≤ (colors (wire Q univ)).card := by
    rcases (F r).eq_empty_or_nonempty with hempty | ⟨v,hv⟩
    · simp [hempty]
    let G (u : Y → Bit) := Function.extend l (u+v) (0 : W → Bit)
    have he (u : Y → Bit) : G u ∘ l = u+v := funext fun i => l.injective.extend_apply _ _ _
    have hi : Function.Injective G := fun u u' hh =>
      add_right_cancel ((he u).symm.trans ((congrArg (· ∘ l) hh).trans (he u')))
    refine Finset.card_le_card_of_injOn G ?_ hi.injOn
    intro u hu
    obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
    have h0 : u+v ∈ wire P univ :=
      (wire P univ).add_mem ((mem_colors _ _).mp hu) ((mem_colors _ _).mp hv)
    have ht : G u ∈ wire Q Bᶜ := by
      rw [restrict_outside l h hs hp,he]
      exact wire_sub _ _ h0
    refine (mem_colors _ _).mpr (fun x _ => ?_)
    by_cases hx : x ∈ B
    · have hz (p : Ends f x) : G u p.val.1 = 0 := by
        by_cases hm : p.val.1 ∈ range l
        · obtain ⟨i,hi⟩ := hm
          have hmem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
            rw [← h,hi]; exact touches_end x hx p⟩
          have hr : u i = v i := congrFun (hu'.trans hv'.symm) ⟨i,hmem⟩
          rw [← hi]
          exact (congrFun (he u) i).trans (by rw [Pi.add_apply,hr,bit_twice])
        exact Function.extend_apply' _ _ _ hm
      exact fun p q _ => (hz p).trans (hz q).symm
    exact ht x hx
  rw [mult_eq,mult_eq]
  have he := Finset.sum_le_sum (s := Finset.univ) fun r _ => hl r
  unfold F at he
  rw [← Finset.card_eq_sum_card_fiberwise (f := R) (s := S)
    (fun _ _ => Finset.mem_univ _),Finset.sum_const,Finset.card_univ, nsmul_eq_mul] at he
  simpa [S,T,Fintype.card_fun,Bit,ZMod.card] using (Nat.cast_le (α := ℝ)).mpr he

end
end ConformalQFT.Lattice.Uniqueness.Tangle
