import ConformalPhi4.Point.BeforeLinear

/-! 移动代表和裸场插入在每一层的有限环面上逐场一致。
收集到小覆盖上造成的差异可在其余步骤之前消去。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Polymer Extraction Ins Dynamics FSp
local instance (priority := high) movingDecEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2800000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m B C : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {X : Finset Blk} {w v : Sequence} {k l : Data A} {y : Blk}
  {n : ℕ} {z : E3} {F : Dynamics.Frame A g m C B}
  (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

theorem SameMark.refl (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (w : Sequence) :
    SameMark A g m n w w := Eventually.of_forall fun _ _ _ _ => rfl

lemma SameMark.join (g m : ℝ) (n : ℕ) (hy : y ∈ X)
    (hw : BeforeShift A {y} w k) :
    SameMark A g m n (joinSeed A g m n X w) w := by
  obtain ⟨b,hb⟩ := hw.bound
  filter_upwards [hb] with a ha _ φ _
  have h₁ : At (residue a y) (atField (unitSeed A g m n X a) φ) := by
    intro Y hY; rw [atField,unit_carries A g m n X y hy Y hY]; rfl
  have h₂ : At (residue a y) (atField (w a) φ) := by
    intro Y hY; rw [atField,ha.2 y (mem_singleton_self _) Y hY]; rfl
  have h := density_collect A g m n X 0 w φ (a := a)
  rw [density₂,pair_zero _ _ h₁ h₂ (adj_refl _),mul_zero,zero_add] at h
  exact h.symm

include room he hc in
theorem SameMark.step (h : SameMark A g m n w v)
    (hw : BeforeShift A X w k) (hv : BeforeShift A X v l) :
    SameMark A g m (n+1) (seqOne A g m n 0 w) (seqOne A g m n 0 v) := by
  obtain ⟨_,ht⟩ := hw.fits.next_bound
  obtain ⟨_,ht'⟩ := hv.fits.next_bound
  obtain ⟨x,hx⟩ := hw.poly.1.1
  have hh : Tendsto (fun a : ℕ => a*P.L) atTop atTop :=
    tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_right _ P.odd.pos) tendsto_id
  filter_upwards [ht,ht',hh.eventually h,eventually_ge_atTop 29] with a hu hu' hd ha _ φ hp
  have hj := located_zero X
  have h₁ := density₁_step ha hc n room.triple he hp hu.1.controlled hj.1
    (hu.2.source P.odd hj) (hu.2 x hx)
  have h₂ := density₁_step ha hc n room.triple he hp hu'.1.controlled hj.1
    (hu'.2.source P.odd hj) (hu'.2 x hx)
  have h₃ : integrate P.L (scalingDimension ε) (lawAt A a)
      (density₁ (a*P.L) A g m n 0 (w (a*P.L))) φ =
      integrate P.L (scalingDimension ε) (lawAt A a)
      (density₁ (a*P.L) A g m n 0 (v (a*P.L))) φ := by
    refine integral_congr_ae ?_
    filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hz
    rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hz
    apply hd
    rw [blend,pow_one]
    exact down_add_periodic hp hz ε
  rw [h₁,h₂,gain_zero,one_mul,next_zero] at h₃
  exact mul_left_cancel₀ (show vacuum a A g m n ≠ 0 from Slice.total_ne _) h₃

include room he hc in
theorem adjustment_null {s : LinearSite A g m n y z} (u : MovingState s)
    (s' : LinearSite A g m (n+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z)) :
    NullMark A g m (n+1) {parentMark P.L y} (u.adjustment s') := by
  obtain ⟨w,hw⟩ := anchored_before room he hc s'.lev s'.mark
  have h₀ := (SameMark.refl A g m (n+1) w).null hw hw
  rw [sub_self] at h₀
  unfold MovingState.adjustment
  generalize hs : Flow.sm P.L y = S
  have hS : S ⊆ Flow.sm P.L y := hs ▸ subset_rfl
  clear hs
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact h₀
  | @insert X S hx ih =>
    have hY := small_legal (P := P) s.lev (hS (mem_insert_self ..))
    have hZ := next_poly (P := P) P.odd hY.1
    have hy := next_mem P.L hY.2.2
    have hj := join_other room hc (n+1) hZ hw
    have hn := (SameMark.join g m (n+1) hy hw).null hj hw
    rw [sum_insert hx,add_comm (_ • _)]
    exact (ih ((subset_insert _ _).trans hS)).blend hn _

include room he in
theorem moving_before (u : MovingPath F y z) (p : Family A)
    (hp : Input A P.κ {y} p) (ep : values p = (u.site 0).mark.val) (i : ℕ) :
    ∃ w : Sequence, BeforeShift A {Initial.anchorAt P.L y i} w (u.v i).value.val ∧
      SameMark A g m i w (advanced A g m p y i) := by
  have h (k) := bare_before room he F.critical hp (mem_singleton_self _) k
  induction i with
  | zero =>
    have hh := h 0
    rw [regionAt,Function.iterate_zero,Function.id_def,propagate] at hh
    rw [u.initial,MovingState.start_val,← ep]
    exact ⟨_,hh,SameMark.refl A g m 0 (advanced A g m p y 0)⟩
  | succ i ih =>
    obtain ⟨w,hw,heq⟩ := ih
    have hb := h i
    rw [show regionAt P.L {y} i = {Initial.anchorAt P.L y i} from Initial.anchor_region ..] at hb
    have hs := heq.step room he F.critical hw hb
    have hw' := hw.one room he F.critical i
    rw [nextRegion,cover,image_singleton,image_singleton] at hw'
    have he' := (u.exact_step i).exact_step
    rw [Frame.advance,Projection.rename_apply] at he'
    rw [he'] at hw'
    have ha := adjustment_null room he F.critical (u.v i) (u.site (i+1))
    obtain ⟨v,hv,hv'⟩ := hs.remove hw' ha
    rw [add_sub_cancel_right] at hv
    rw [advanced_step]
    exact ⟨v,hv,hv'⟩

end
end ConformalPhi4.Volume
