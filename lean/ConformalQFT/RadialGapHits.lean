import ConformalQFT.RadialGapCollect

/-! The correction at a moving point always hits another label. Consume
the extra polymer weight at this contact and then use the crude bound. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Point.Labels Classical Dynamics.Frame
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ}
    {ι : Type} [DecidableEq ι] {s e : Finset ι} {i : ι} {p : ι → Packet A}
    {w w' : Sequence} {W : Finset Blk} {y : Blk} {a t : ℝ}
    [NeZero P.L]
local notation "W₀" => wickPrice P ε Wick.Power.linear
local notation "J" => crude U C r
local notation "T" => Point.contactCap P ε r

def sepFactor (y z : Blk) := (2:ℝ)^(-Point.separation y z/2)

lemma hit_bound (d : Limit.PointCase F U ν) (n k : ℕ) (hi : i ∉ s)
    (hs : (insert i s).card ≤ r) (he : e ∈ groups s)
    (hW : IsPoly P.L 0 W) (h₈ : W.card ≤ 8) (hy : (p i).site ∈ W)
    (hp : ∀ j ∈ insert i s, AtCenter P l (p j).site)
    (hr : ∀ j ∈ insert i s, (p j).IsReal) (ha : 0 < a)
    (hb : ∀ j ∈ s, Weighted 1 (p j) a) (hz : Spare (p i).value W₀)
    (hd : ∀ j ∈ s, sepFactor (p i).site (p j).site ≤ t) :
    Carried F n l k (hit A g m n W i s (fun j => (p j).seq) e)
      (J^l * (t * T * a^s.card)) := by
  obtain ⟨⟨j,hj⟩,hsub⟩ := mem_groups.mp he
  have hn : i ∉ s \ e := fun h => hi (mem_sdiff.mp h).1
  have hf : i ∉ e := fun h => hi (hsub h)
  let b := Function.update (fun _ : ι => a) i W₀
  have hbi : b i = W₀ := Function.update_self ..
  have hb' (u) (hu : u ∈ s) : b u = a :=
    Function.update_of_ne (show u ≠ i from fun h => hi (h ▸ hu)) ..
  have hc (u) (hu : u ∈ insert i e) : Weighted (0+1) (p u) (b u) ∧ 0 < b u := by
    rw [zero_add]
    rcases mem_insert.mp hu with rfl|hu
    · rw [hbi]; exact ⟨Weighted.of_spare hz,wickPrice_pos A _⟩
    rw [hb' _ (hsub hu)]
    exact ⟨hb _ (hsub hu),ha⟩
  obtain ⟨z,hz',hseq,hre,hcost⟩ := contacts_packet d.ctx d.ready.1.toRoom n hW h₈ hy
    (p := 0) (t := 1) (a := b) (s := insert i e) le_rfl zero_le_one (by norm_num) p
    (fun u h => (hc u h).1) (fun u h => (hc u h).2)
    (fun u h => hr u (insert_subset_insert i hsub h))
    (.inr ⟨j,mem_insert_of_mem hj,rfl⟩) (Point.sep_gap _ _)
  let q := Function.update p i z
  have hqi : q i = z := Function.update_self ..
  have hq (u) (hu : u ∈ s) : q u = p u :=
    Function.update_of_ne (show u ≠ i from fun h => hi (h ▸ hu)) ..
  let f := insert i (s \ e)
  have hfs : f ⊆ insert i s := insert_subset_insert _ sdiff_subset
  let b₀ := t * T * a^e.card
  let c := Function.update (fun _ : ι => a) i b₀
  have hci : c i = b₀ := Function.update_self ..
  have hcs (u) (hu : u ∈ s) : c u = a :=
    Function.update_of_ne (show u ≠ i from fun h => hi (h ▸ hu)) ..
  have ht : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) (hd j (hsub hj))
  have hT := Point.contactCap_pos A r
  have hu : 0 < b₀ := by unfold b₀; positivity
  have hc₀ : Anchored.size z.value ≤ b₀ := by
    refine (hcost.size le_rfl).trans ?_
    rw [prod_insert hf,hbi,prod_congr rfl (fun u h => hb' u (hsub h)),prod_const,
      neg_mul,one_mul,← mul_assoc (Volume.unitCost ..),← mul_assoc]
    have h₀ := Point.contactCap_le A ((card_le_card (insert_subset_insert i hsub)).trans hs)
      (Or.inr (rfl : W₀ = W₀))
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hd j (hsub hj)) h₀
      (mul_pos (Volume.unitCost_pos ..) (wickPrice_pos A _)).le ht.le) (pow_nonneg ha.le _)
  have hh (u) (h : u ∈ f) : AtCenter P l (q u).site ∧ (q u).IsReal ∧
      0 < c u ∧ Anchored.size (q u).value ≤ c u := by
    rcases mem_insert.mp h with rfl|h
    · rw [hqi,hci]
      exact ⟨by rw [hz']; exact hp _ (mem_insert_self ..),hre,hu,hc₀⟩
    have hv := (mem_sdiff.mp h).1
    rw [hq u hv,hcs u hv]
    exact ⟨hp u (mem_insert_of_mem hv),hr u (mem_insert_of_mem hv),ha,(hb u hv).size zero_le_one⟩
  have h := crude_bound d n l k (insert_nonempty i (s \ e)) ((card_le_card hfs).trans hs)
    (fun u h => (hh u h).1) (fun u h => (hh u h).2.1)
    (fun u h => (hh u h).2.2.1) (fun u h => (hh u h).2.2.2)
  have hv : (∏ u ∈ insert i (s \ e), c u) = t * T * a^s.card := by
    rw [prod_insert hn,hci,prod_congr rfl (fun u h => hcs u (mem_sdiff.mp h).1),prod_const]
    unfold b₀
    rw [mul_assoc (t*T),← pow_add,card_sdiff_of_subset hsub,Nat.add_sub_of_le (card_le_card hsub)]
  rw [hv] at h
  unfold hit pinAt
  have heq (u) (h : u ∈ f) : (q u).seq = Function.update (fun j => (p j).seq) i
      (seqContacts A g m n W (fun j => (p j).seq) (insert i e)) u := by
    by_cases he' : u = i
    · rw [he',hqi,hseq,Function.update_self]
    rw [hq u (mem_sdiff.mp ((mem_insert.mp h).resolve_left he')).1,Function.update_of_ne he']
  rw [← many_eq A g m n heq]
  exact h

lemma debit_bound (d : Limit.PointCase F U ν) (k : ℕ) (hi : i ∉ s)
    (hs : (insert i s).card ≤ r) (hy : AtCenter P l y)
    (hp : ∀ j ∈ s, AtCenter P l (p j).site) (hr : ∀ j ∈ s, (p j).IsReal)
    (ha : 0 < a) (hb : ∀ j ∈ s, Weighted 1 (p j) a)
    (ht : 0 < t) (hd : ∀ j ∈ s, sepFactor y (p j).site ≤ t)
    (hw : Debit A g m n y W₀ w False) :
    Carried F n l k (pinAt A g m n i s (fun j => (p j).seq) w)
      ((2:ℝ)^r * (J^l * (t * T * a^s.card))) := by
  obtain ⟨V,z,hV,h₈,hy',hz,hz',hz'',he⟩ := debit_identity d n hi
    (u := fun j => (p j).seq) (fun j _ => (p j).before.admitted) hw
  let q := Function.update p i z
  have hqi : q i = z := Function.update_self ..
  have hq (u) (hu : u ∈ s) : q u = p u :=
    Function.update_of_ne (show u ≠ i from fun h => hi (h ▸ hu)) ..
  have hh : (fun j => (q j).seq) = Function.update (fun j => (p j).seq) i z.seq := by
    funext j
    by_cases hj : j = i
    · rw [hj,hqi,Function.update_self]
    simp [q,hj]
  rw [← hh] at he
  have hh' (u) (h : u ∈ insert i s) : AtCenter P l (q u).site ∧ (q u).IsReal := by
    rcases mem_insert.mp h with rfl|h
    · rw [hqi,hz]; exact ⟨hy,hz'⟩
    rw [hq u h]; exact ⟨hp u h,hr u h⟩
  have h₁ := Carried.sum d (fun e he => hit_bound d n k hi hs (e := e) he hV h₈
    (p := q) (by rw [hqi,hz]; exact hy') (fun j hj => (hh' j hj).1) (fun j hj => (hh' j hj).2)
    ha (fun j hj => by rw [hq j hj]; exact hb j hj) (by rw [hqi]; exact hz'')
    (t := t) (fun j hj => by rw [hq j hj,hqi,hz]; exact hd j hj))
  have h₂ := h₁.mul d (-1)
  rw [neg_one_smul,abs_neg,abs_one,one_mul,sum_const,nsmul_eq_mul] at h₂
  have h₃ : (groups s).card ≤ 2^r :=
    (card_le_card (erase_subset _ _)).trans ((card_powerset s).le.trans
      (Nat.pow_le_pow_right (by decide) ((card_le_card (subset_insert i s)).trans hs)))
  have := crude_pos U C r
  have := Point.contactCap_pos A r
  exact (h₂.congr he).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h₃) (by positivity))

lemma correction (d : Limit.PointCase F U ν) (k : ℕ) (hi : i ∉ s)
    (hs : (insert i s).card ≤ r) (hy : AtCenter P l y)
    (hp : ∀ j ∈ s, AtCenter P l (p j).site) (hr : ∀ j ∈ s, (p j).IsReal)
    (ha : 0 < a) (hb : ∀ j ∈ s, Weighted 1 (p j) a)
    (ht : 0 < t) (hd : ∀ j ∈ s, sepFactor y (p j).site ≤ t)
    (hw : Admitted A w) (hw' : Admitted A w') (he : Deduction A g m n y W₀ a w w' False) :
    Carried F n l k (pinAt A g m n i s (fun j => (p j).seq) w -
      pinAt A g m n i s (fun j => (p j).seq) w')
      ((2:ℝ)^r * (J^l * (t * T * a^(insert i s).card))) := by
  obtain ⟨S,c,u,hc,hu,h⟩ := he
  have hh := Carried.sum d (fun b hb' =>
    (debit_bound d k hi hs hy hp hr ha hb ht hd (hu b hb')).mul d (c b))
  refine (hh.congr (pin_linear g m n hi hw hw' c u
    (fun b hb => (hu b hb).admitted d.ready.1 F.critical) h)).mono ?_
  rw [← sum_mul,card_insert_of_notMem hi,pow_succ]
  have := crude_pos U C r
  have := Point.contactCap_pos A r
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end
end ConformalQFT.Radial.Mark
