import ConformalPhi4.Point.UnitPacket

/-! 多标记末端值的共同聚点。固定同一个趋向无穷的超滤子取得
线性恒等式。对裸场积，已由通常的极限证明它与选择无关。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Point.Labels Dynamics
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {y : Blk} {v : Data A}
  {w : Sequence} {u : ι → Sequence}

def alongVolume : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
instance : alongVolume.NeBot := by unfold alongVolume; infer_instance
lemma alongVolume_le : alongVolume ≤ atTop := Ultrafilter.of_le _

def finiteRead (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ)
    (s : Finset ι) (u : ι → Sequence) (q : ℕ) :=
  manyPayoff A g m q l n (fun i => u i (sideAt P.L q l)) s

def readMany (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ)
    (s : Finset ι) (u : ι → Sequence) :=
  limUnder alongVolume (finiteRead A g m n l s u)

def Admitted (A : D.Dynamics P ε) (w : Sequence) :=
  ∃ (b : ℝ), ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    NormBound A P.κ (w a) b ∧ ∃ x, At x (w a)

omit [NeZero P.L] in
lemma BeforeShift.admitted {B : Finset Blk} (h : BeforeShift A B w v) : Admitted A w := by
  obtain ⟨b,hb⟩ := h.bound
  obtain ⟨y,hy⟩ := h.poly.1.1
  exact ⟨b,hb.mono fun _ h _ => ⟨h.1,_,h.2 _ hy⟩⟩

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hu : ∀ i ∈ s, Admitted A (u i))

omit [DecidableEq ι] in
include hu in
lemma usable_side (l : ℕ) :
    ∀ᶠ q in atTop, Usable (2*P.κ) (fun i => u i (sideAt P.L q l)) s := by
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id
  choose! c h using fun i hi => hu i hi
  filter_upwards [(eventually_all_finset s).mpr fun i hi => ht.eventually (h i hi)] with q hh i hi
  exact ⟨(hh i hi).1.double.controlled,(hh i hi).2⟩

include room he hc hu in
lemma admitted_group (n : ℕ) {t : Finset ι} (ht : t ⊆ s) (hne : t.Nonempty) :
    Admitted A (seqGroup A g m n u t) := by
  choose! c h using fun i hi => hu i hi
  have hm : Tendsto (fun a : ℕ => a*P.L) atTop atTop :=
    tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_right a P.odd.pos) tendsto_id
  refine ⟨groupBound P t c,?_⟩
  filter_upwards [(eventually_all_finset t).mpr fun i hi => hm.eventually (h i (ht hi)),
    eventually_ge_atTop 29] with a hh ha _
  obtain ⟨i,hi⟩ := hne
  obtain ⟨x,hx⟩ := (hh i hi).2
  exact ⟨group_bound room ha he hc n (w := fun i => u i (a*P.L))
    (fun j hj => (hh j hj).1.double) (fun j hj => (hh j hj).2),_,torusGroup_at A g m n hi hx⟩

include room he hc in
lemma admitted_one (hw : Admitted A w) (n : ℕ) : Admitted A (seqOne A g m n 0 w) := by
  have h := admitted_group room he hc (u := fun _ : Unit => w)
    (s := {()}) (fun _ _ => hw) n subset_rfl (singleton_nonempty _)
  have e : seqOne A g m n 0 w = seqGroup A g m n (fun _ : Unit => w) {()} := by
    funext a _
    exact (torusGroup_single a A g m n (fun _ : Unit => w (a*P.L)) ()).symm
  rwa [e]

include rt hc hu in
lemma finite_end (n : ℕ) :
    ∃ b, ∀ᶠ q in atTop, ‖finiteRead A g m n 0 s u q‖ ≤ b := by
  choose! c h using fun i hi => hu i hi
  have ht : Tendsto (fun q : ℕ => q+3) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_id
  refine ⟨∏ i ∈ s, c i,?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => ht.eventually (h i hi)),
    usable_side hu 0,eventually_ge_atTop 26] with q hh hw ha
  refine (manyPayoff_end rt hc (by omega : 29 ≤ q+3) n hw).trans
    (prod_le_prod (fun i _ => sum_nonneg fun _ _ => by positivity) ?_)
  intro i hi
  obtain ⟨x,hx⟩ := (hh i hi).2
  refine le_trans (sum_le_sum fun X _ => ?_) ((hh i hi).1.total hx)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (norm_nonneg _)

include room he hc hu in
lemma finiteRead_step (n l : ℕ) :
    finiteRead A g m n (l+1) s u =ᶠ[atTop] fun q =>
      finiteRead A g m (n+1) l s (fun i => seqOne A g m n 0 (u i)) q +
      ∑ Q ∈ (parts s).erase (singles s), finiteRead A g m (n+1) l Q (seqGroup A g m n u) q := by
  filter_upwards [usable_side hu (l+1),eventually_ge_atTop 26] with q hw ha
  exact manyPayoff_step hc room.triple he (by omega : 29 ≤ q+3) l n hw

private lemma ultra_bound {f : ℕ → ℂ} {b : ℝ} (h : ∀ᶠ q in atTop, ‖f q‖ ≤ b) :
    ∃ z, Tendsto f alongVolume (𝓝 z) := by
  let u := (Ultrafilter.of (atTop : Filter ℕ)).map f
  have hh : Metric.closedBall (0:ℂ) b ∈ u := by
    change ∀ᶠ q in alongVolume, f q ∈ Metric.closedBall (0:ℂ) b
    exact (h.filter_mono alongVolume_le).mono fun _ hq => by simpa using hq
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' u hh
  exact ⟨z,hz⟩

include room rt he hc hu in
theorem readMany_limit (n l : ℕ) :
    Tendsto (finiteRead A g m n l s u) alongVolume (𝓝 (readMany A g m n l s u)) := by
  induction l generalizing n ι with
  | zero =>
    obtain ⟨_,hb⟩ := finite_end rt hc hu n
    obtain ⟨z,hz⟩ := ultra_bound hb
    rw [readMany,hz.limUnder_eq]; exact hz
  | succ l ih =>
    have h₁ := ih (u := fun i => seqOne A g m n 0 (u i))
      (s := s) (fun i hi => admitted_one room he hc (hu i hi) n) (n+1)
    have h₂ (Q) (hQ : Q ∈ (parts s).erase (singles s)) :=
      ih (u := seqGroup A g m n u) (s := Q) (fun t ht => by
        have h := piece_subset (mem_erase.mp hQ).2 ht
        exact admitted_group room he hc hu n h.2 h.1) (n+1)
    have hh := (h₁.add (tendsto_finsetSum _ h₂)).congr'
      ((finiteRead_step room he hc hu n l).filter_mono alongVolume_le).symm
    rw [readMany,hh.limUnder_eq]; exact hh

include room rt he hc hu in
theorem readMany_step (n l : ℕ) :
    readMany A g m n (l+1) s u =
      readMany A g m (n+1) l s (fun i => seqOne A g m n 0 (u i)) +
      ∑ Q ∈ (parts s).erase (singles s), readMany A g m (n+1) l Q (seqGroup A g m n u) := by
  refine tendsto_nhds_unique (readMany_limit room rt he hc hu n (l+1))
    ((Tendsto.add ?_ (tendsto_finsetSum _ ?_)).congr'
      ((finiteRead_step room he hc hu n l).filter_mono alongVolume_le).symm)
  · exact readMany_limit room rt he hc (fun i hi => admitted_one room he hc (hu i hi) n) _ _
  intro Q hQ
  exact readMany_limit room rt he hc (fun t ht => by
    have h := piece_subset (mem_erase.mp hQ).2 ht
    exact admitted_group room he hc hu n h.2 h.1) _ _

end
end ConformalPhi4.Volume
