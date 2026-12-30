import ConformalQFT.RadialGapCarry

/-! Early integration with several labels. If two labels still occur
separately at the final layer, the two anchors coincide and this term
of the expansion is zero. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Point.Labels Polymer Extraction Ins Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ}
    {ι : Type} [DecidableEq ι] {s : Finset ι} {p : ι → Packet A}
    {a : ι → ℝ} {u v : ι → Sequence}

lemma anchor_tail (L l : ℕ) (y : Blk) :
    Initial.anchorAt L (parentMark L y) l = Initial.anchorAt L y (l+1) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Initial.anchor_step,ih]; rfl

def AtCenter (P : Plan N) (l : ℕ) (y : Blk) := Initial.anchorAt P.L y l = Δ₀

lemma AtCenter.next {y : Blk} (h : AtCenter P (l+1) y) : AtCenter P l (parentMark P.L y) :=
  (anchor_tail ..).trans h

lemma field_at (p : Packet A) :
    ∀ᶠ c : ℕ in atTop, ∀ [NeZero c], ∀ φ, At (residue c p.site) (atField (p.seq c) φ) := by
  filter_upwards [p.before.bound.choose_spec] with c hc _ φ X hn
  rw [atField,hc.2 _ (mem_singleton_self _) X hn]
  rfl

variable [NeZero P.L]

def many (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (s : Finset ι) (u : ι → Sequence) : Cylinder :=
  fun c _ => observed c A g m n s u

lemma many_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (he : ∀ i ∈ s, u i = v i) :
    many A g m n s u = many A g m n s v := by
  funext c _ φ
  refine coeff_congr fun t ht => ?_
  rw [corners,corners]
  exact congrArg (fun z => Z _ (_ + z)) (sum_congr rfl fun i hi => by dsimp only; rw [he i (ht hi)])

lemma many_one (g m : ℝ) (n : ℕ) (i : ι) (p : ι → Packet A) :
    Same (insertF A g m n (p i).seq) (many A g m n {i} (fun j => (p j).seq)) := by
  filter_upwards [field_at (p i)] with c hc _ φ _
  unfold many observed densityMany Z insertF density₁
  rw [mixed_single,gas_add adj_refl (fun _ _ => adj_symm) _ _ _ (hc φ),add_sub_cancel_left]
  simp [FluctuationLaw.smearSource,Marked]

lemma many_vanish (g m : ℝ) (n : ℕ) (hs : 1 < s.card)
    (hp : ∀ i ∈ s, (p i).site = Δ₀) :
    Same 0 (many A g m n s (fun i => (p i).seq)) := by
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hs
  filter_upwards [field_at (p i), field_at (p j)] with c ha hb _ φ _
  have h : At (residue c Δ₀) (atField ((p i).seq c) φ) := hp i hi ▸ ha φ
  have h' : At (residue c Δ₀) (atField ((p j).seq c) φ) := hp j hj ▸ hb φ
  unfold many observed densityMany Z
  rw [← insert_erase hi, mixed_around adj_refl (fun _ _ => adj_symm) (notMem_erase i s) h,
    around_touch adj_refl (fun _ _ => adj_symm) (mem_erase.mpr ⟨hn.symm,hj⟩) h' h]
  rfl

lemma single_carried (d : Limit.PointCase F U ν) (n k : ℕ) (p : Packet A)
    (hs : p.site = Δ₀) (hp : p.IsReal) :
    Carried F n 0 k (insertF A g m n p.seq) (Anchored.size p.value) := by
  obtain ⟨y,hy,v,w,hw⟩ := p
  change y = Δ₀ at hs
  subst y
  let u : A.RealV := ⟨v,hp⟩
  obtain ⟨z,hz,hq⟩ := carry_single d n k u hw
  unfold Carried
  rw [Nat.zero_add]
  exact ⟨u,z,le_rfl,hz,hq⟩

lemma many_end (d : Limit.PointCase F U ν) (n k : ℕ) (hs : s.Nonempty)
    (hp : ∀ i ∈ s, (p i).site = Δ₀) (hr : ∀ i ∈ s, (p i).IsReal)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, Anchored.size (p i).value ≤ a i) :
    Carried F n 0 k (many A g m n s (fun i => (p i).seq)) (∏ i ∈ s, a i) := by
  by_cases h : 1 < s.card
  · exact ((Carried.zero d n 0 k).congr (many_vanish g m n h hp)).mono
      (prod_nonneg fun _ hi => (ha _ hi).le)
  obtain ⟨i,hi⟩ := hs
  have ht := ((single_carried d n k (p i) (hp i hi) (hr i hi)).congr (many_one g m n i p)).mono
    (hb i hi)
  rw [Point.one_piece h hi,prod_singleton]
  exact ht

lemma advance_many (d : Limit.PointCase F U ν) {b : ℝ} {c : Finset (Finset ι) → ℝ}
    (hu : ∀ i ∈ s, Admitted A (u i))
    (h : Carried F (n+1) l k (many A g m (n+1) s (fun i => seqOne A g m n 0 (u i))) b)
    (hc : ∀ Q ∈ (parts s).erase (singles s),
      Carried F (n+1) l k (many A g m (n+1) Q (seqGroup A g m n u)) (c Q)) :
    Carried F n (l+1) k (many A g m n s u) (b + ∑ Q ∈ (parts s).erase (singles s), c Q) := by
  refine (h.add (Carried.sum d hc)).prepend ?_
  have hm : Tendsto (fun a : ℕ => a*P.L) atTop atTop :=
    tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_right a P.odd.pos) tendsto_id
  choose! b hb using hu
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => hm.eventually (hb i hi)),
    eventually_ge_atTop 29] with a hh ha _ φ hp
  have hw : Usable (2*P.κ) (fun i => u i (a*P.L)) s :=
    fun i hi => ⟨(hh i hi).1.double.controlled,(hh i hi).2⟩
  have he := densityMany_step ha F.critical d.ready.1.triple d.ready.2.2.1
    (w := fun i => u i (a*P.L)) (s := s) (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2) n hp
  refine ⟨he.1,he.2.trans ?_⟩
  exact congrArg (fun z => vacuum a A g m n * (many A g m (n+1) s
    (fun i => seqOne A g m n 0 (u i)) a φ + z))
    (sum_cylinder _ (fun Q => many A g m (n+1) Q (seqGroup A g m n u)) a φ).symm

end
end ConformalQFT.Radial.Mark
