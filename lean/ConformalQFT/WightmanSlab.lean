import ConformalQFT.WightmanRigid

/-! Transfer through a Euclidean slab with bounded insertions. In the
adjoint slab the inserted word is reflected about the middle plane. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1100000
variable {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] {V : Word → H}

lemma positive_side (x : R3) : x ∈ timePlane.side ↔ 0 < x 0 := Plane.time_side x

def vec (V : Word → H) (w : List Test) : H := by
  classical
  exact if hw : supported timePlane.side w then V ⟨w,hw⟩ else 0

lemma vec_eq {u : List Test} (hu : supported timePlane.side u) : vec V u = V ⟨u,hu⟩ := by
  classical
  rw [vec,dif_pos hu]

@[simp] lemma vec_word (V : Word → H) (u : Word) : vec V u.val = V u := vec_eq u.property
@[simp] lemma vec_nil (V : Word → H) : vec V [] = V emptyWord := vec_eq emptyWord.property

variable [InnerProductSpace ℂ H]

omit [IsProbabilityMeasure ν] in
lemma RealizesWords.inner (hv : RealizesWords ν V) {u v : List Test}
    (hu : supported timePlane.side u) (hw : supported timePlane.side v) :
    ⟪vec V u,vec V v⟫_ℂ = expect ν (carry flip u ++ v) := by
  rw [vec_eq hu,vec_eq hw,hv.2,gram_expect]

lemma motion_inner (hi : IsScaleInvariantField Δ ν) (A : Rigid) (w u v : List Test) :
    expect ν (carry flip (w ++ carry A u) ++ v) =
      expect ν (carry flip u ++ (carry (dual A * flip) w ++ carry (dual A) v)) := by
  rw [← expect_move hi (dual A),carry_append,carry_append,carry_append,carry_comp,
    carry_comp,carry_comp]
  have he : dual A * (flip * A) = flip := by
    rw [dual,← mul_assoc,mul_assoc _ flip flip,flip_sq,mul_one,mul_assoc,inv_mul_cancel,mul_one]
  rw [mul_assoc,he,expect_exchange,List.append_assoc]

lemma moved_inner (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    (A : Rigid) (u v : Word)
    (hu : supported timePlane.side (carry A u.val))
    (hw : supported timePlane.side (carry (dual A) v.val)) :
    ⟪vec V (carry A u.val),V v⟫_ℂ = ⟪V u,vec V (carry (dual A) v.val)⟫_ℂ := by
  rw [vec_eq hu,vec_eq hw,hv.2,hv.2,gram_expect,gram_expect]
  simpa only [carry,List.map_nil,List.nil_append] using! motion_inner hi A [] u.val v.val

lemma shift_side {a : R3} (ha : 0 ≤ a 0) {w : List Test} (hw : supported timePlane.side w) :
    supported timePlane.side (carry (shift a) w) := by
  refine carry_inside hw fun f hf x hx => (positive_side _).mpr ?_
  rw [shift_apply,PiLp.add_apply]
  exact add_pos_of_pos_of_nonneg ((positive_side _).mp ((hw f hf).2 hx)) ha

lemma support_append {D : Set R3} {w u : List Test} (hw : supported D w) (hu : supported D u) :
    supported D (w ++ u) :=
  fun f hf => (List.mem_append.mp hf).elim (hw f) (hu f)

def slab (t : ℝ) := {x : R3 | 0 < x 0 ∧ x 0 < t}

lemma slab_left {w : List Test} {t : ℝ} (hw : supported (slab t) w) : supported timePlane.side w :=
  fun f hf => ⟨(hw f hf).1,fun x hx => (positive_side x).mpr ((hw f hf).2 hx).1⟩

lemma slab_right {w : List Test} {a : R3} (hw : supported (slab (a 0)) w) :
    supported timePlane.side (carry (dual (shift a) * flip) w) := by
  refine carry_inside hw fun f hf x hx => (positive_side _).mpr ?_
  rw [dual_shift,rigid_mul,shift_apply,PiLp.add_apply,PiLp.neg_apply,flip_time,flip_time]
  linarith [((hw f hf).2 hx).2]

variable [CompleteSpace H]

lemma transfer_exists (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    {a : R3} (ha : 0 ≤ a 0) {w : List Test} (hw : supported (slab (a 0)) w) :
    ∃ T : Op H, ‖T‖ ≤ 1 ∧ ∀ u : Word, T (V u) = vec V (w ++ carry (shift a) u.val) := by
  let A := shift a
  have hA : dual A = shift (-flip a) := dual_shift a
  have hB (u : Word) : supported timePlane.side (carry (dual A) u.val) := by
    rw [hA]
    exact shift_side (by simpa) u.property
  let L (u : Word) : Word := ⟨w ++ carry A u.val,
    support_append (slab_left hw) (shift_side ha u.property)⟩
  let R (u : Word) : Word := ⟨carry (dual A * flip) w ++ carry (dual A) u.val,
    support_append (slab_right hw) (hB u)⟩
  have h : AdjointPair V L R := by
    intro u v
    rw [hv.2,hv.2,gram_expect,gram_expect]
    exact motion_inner hi A w u.val v.val
  obtain ⟨T,hT,he⟩ := hv.operator h
  exact ⟨T,hT,fun u => (he u).trans (vec_word V (L u)).symm⟩

def transfer (V : Word → H) (a : R3) (w : List Test) : Op H := by
  classical
  exact if h : ∃ T : Op H, ‖T‖ ≤ 1 ∧ ∀ u : Word, T (V u) = vec V (w ++ carry (shift a) u.val)
    then h.choose else 0

omit [CompleteSpace H] in
lemma transfer_norm (V : Word → H) (a : R3) (w : List Test) : ‖transfer V a w‖ ≤ 1 := by
  unfold transfer
  split
  next h => exact h.choose_spec.1
  simp

lemma transfer_vec (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    {a : R3} (ha : 0 ≤ a 0) {w u : List Test} (hw : supported (slab (a 0)) w)
    (hu : supported timePlane.side u) :
    transfer V a w (vec V u) = vec V (w ++ carry (shift a) u) := by
  rw [vec_eq hu,transfer,dif_pos (transfer_exists hi hv ha hw)]
  exact (transfer_exists hi hv ha hw).choose_spec.2 ⟨u,hu⟩

def transOp (V : Word → H) (a : R3) := transfer V a []

omit [CompleteSpace H] in
lemma trans_norm (V : Word → H) (a : R3) : ‖transOp V a‖ ≤ 1 := transfer_norm ..

lemma trans_vec (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    {a : R3} (ha : 0 ≤ a 0) {u : List Test} (hu : supported timePlane.side u) :
    transOp V a (vec V u) = vec V (carry (shift a) u) :=
  transfer_vec hi hv ha (w := []) (by simp [supported]) hu

lemma trans_apply (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    {a : R3} (ha : 0 ≤ a 0) (u : Word) :
    transOp V a (V u) = vec V (carry (shift a) u.val) := by
  rw [← vec_word V u,trans_vec hi hv ha u.property]

lemma trans_zero (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V) : transOp V 0 = 1 := by
  refine hv.ext fun u => ?_
  rw [trans_apply hi hv (by simp),shift_zero,carry_one,vec_word]
  rfl

lemma trans_add (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    {a b : R3} (ha : 0 ≤ a 0) (hb : 0 ≤ b 0) :
    transOp V (a+b) = transOp V a * transOp V b := by
  refine hv.ext fun u => ?_
  change _ = transOp V a (transOp V b (V u))
  rw [trans_apply hi hv (show 0 ≤ (a+b) 0 from add_nonneg ha hb),
    trans_apply hi hv hb,trans_vec hi hv ha (shift_side hb u.property),carry_comp,shift_shift]

lemma trans_star (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    {a : R3} (ha : 0 ≤ a 0) : star (transOp V a) = transOp V (-flip a) := by
  have he : 0 ≤ (-flip a) 0 := by simpa
  refine hv.ext fun u => hv.ext_vec fun v => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    trans_apply hi hv ha,trans_apply hi hv he]
  have h := moved_inner hi hv (shift a) v u (shift_side ha v.property)
    (by rw [dual_shift]; exact shift_side he u.property)
  rw [dual_shift] at h
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h

end
end ConformalQFT.Spacetime.Wick
