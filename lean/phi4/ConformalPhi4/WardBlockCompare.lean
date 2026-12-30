import ConformalPhi4.WardBlockRotateSource

/-! Exact recentering at any fixed integer site, through both pieces of the cutoff. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {f : Test}
variable [NeZero P.L] (d : WardCase F U ν) (hf : HasCompactSupport f)
open MobileSource
open Initial (recenter recenter_test)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

lemma cascade_free (A : D.Dynamics P ε) (g m : ℝ) (a : ℕ) [NeZero a] (k : ℕ)
    (v : RootChange A g m k) (j i : ℕ) :
    cascade A g m a i (k+j) (periodicFree A g m k v j (longSide P.L a i)) =
      periodicFree A g m k v (j+i) a := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [cascade,show j+(i+1) = j+1+i by omega,← ih (j+1),periodicFree]
    rfl

include d hf in
lemma WardCase.after_nonzero {r : ℕ} {x : R3} (hr : Encloses (Initial.boxAt x r) f)
    (n l : ℕ) : ∀ᶠ q in atTop,
      (after A g m n l (offset_confined hr A n).compact (f ∘ euclid) (bulkF A g m n) q).re ≠ 0 := by
  obtain ⟨room,rt,he,hsingle,_⟩ := d.ready
  have hb := Initial.boxAt_poly P.odd.pos x r
  let S := Initial.boxAt x r
  let H := Initial.offset A n f
  let r₀ := (terminal A g m (n+l) (run A g m n S f H l)).re
  have hv : 1 ≤ Real.exp (variance D (scalingDimension ε) P.L n l f / 2) * r₀ := by
    choose u hu using fun q => D.exists_cut (scalingDimension ε) P.odd.pos d.positive m n l q
    exact vol_jensen P.odd.pos d.positive hu hf (hsingle A g m d.positive F.critical n l f hf S hb
      hr H (Initial.H_shift D (Initial.dim_lower A) P.L1.le n f) u hu)
  have hh : 0 < r₀ := pos_of_mul_pos_right (zero_lt_one.trans_le hv) (Real.exp_pos _).le
  let z := Real.exp (quadratic (f ∘ euclid) (band A l) / 2)
  have hz : Complex.exp ((quadratic (f ∘ euclid) (band A l):ℂ)/2) = (z:ℂ) := by
    simp [z,Complex.ofReal_exp]
  have ht := (Complex.continuous_re.tendsto _).comp
    (after_single room rt he F.critical n l hb (offset_confined hr A n)
      (Initial.Encloses.located hr hf))
  rw [hz,Complex.re_ofReal_mul] at ht
  exact ht.eventually_ne (mul_pos (Real.exp_pos _) hh).ne'

variable {x : A.Tangent} {k : ℕ} {w : Volume.Sequence}
    (hx : ‖x‖ ≤ 1/10) (hw : DerivativeLift A g m k x w)

def WardCase.movedRoot (d : WardCase F U ν) (hx : ‖x‖ ≤ 1/10)
    (hw : DerivativeLift A g m k x w) (z : Volume.Grid) : RootChange A g m k :=
  physicalChange F d.ready.1.toRoom k x hx _ (hw.relocate z)

include d hx hw in
theorem WardCase.moved_eq (i l : ℕ) (z : Volume.Grid) :
    ∀ᶠ q in atTop,
      let a := sideAt P.L q l
      let u := (displacement P i z).ofLp
      let V := responseMarks A g m a k i x w (reduce (longSide P.L a i) z)
      let W := periodicFree A g m k (d.movedRoot hx hw z) i a
      Covaries a u (density₀ a A g m (k+i)) (density₀ a A g m (k+i)) ∧
        Covaries a u (density₁ a A g m (k+i) 0 V) (density₁ a A g m (k+i) 0 W) := by
  obtain ⟨b,hb⟩ := hw.2
  obtain ⟨room,_,he,_⟩ := d.ready
  filter_upwards [(side_limit P i l).eventually hb,eventually_ge_atTop 26] with q hq hq'
  intro a u V W
  let e := longSide P.L a i
  have ha : 29 ≤ a := (show 29 ≤ q+3 by omega).trans (sideAt_ge P.odd.pos q l)
  have hl : 29 ≤ e := ha.trans (longSide_ge P _ _)
  have h₁ := physical_rooted hx hl room F (v := w) hq k (reduce e z)
  have h₂ := physical_rooted hx hl room F (v := relocate z w)
    (relocate_bound (w := w) z hq) k (0:Site e)
  have h₀ : sectionCell (0:Site e) = Δ₀ := by
    refine Blk.ext rfl ?_
    ext i; simp [sectionCell,Volume.block,Volume.rep,Δ₀]
  rw [h₀] at h₂
  have heq := cascade_covariant (a := a) (u := Volume.offset z) F.critical ha room he k i h₁ h₂
    (fun _ h => density_rot F.critical hl h k z)
    (fun _ h => mark_rot F.critical hl h k x w z)
  have hd := cascade_free A g m a k (d.movedRoot hx hw z) 0 i
  rw [zero_add,add_zero] at hd
  unfold W
  rw [← hd]
  exact heq

theorem WardCase.recenter_exact (i l : ℕ) (z : Volume.Grid) :
    ∀ᶠ q in atTop, readSite A g m hf k i l x w q (reduce (sitePeriod P i l q) z) =
      periodicRoot A g m hf k i l (d.movedRoot hx hw z) z q := by
  let t := displacement P i z
  let b := chooseBox f hf
  let p := recenter f hf t
  have h : Encloses (Initial.boxAt (-t) b.r) p := (recenter_test b.bounded t).encloses b.radius
  have hr := recenter_compact hf t
  filter_upwards [d.moved_eq hx hw i l z,d.after_nonzero hr h (k+i) l] with q ht hb
  let h' := (offset_confined h A (k+i)).compact
  have hc := centered_covariant A hf (k+i) t (fixed_offset hf A (k+i)).compact h' ht.1 ht.2
  exact (congrArg Complex.re hc).trans
    (centered_value F.critical (k+i) l q h' (p ∘ euclid)
      (periodicFree A g m k (d.movedRoot hx hw z) i) hb)

theorem WardCase.fixed_site : d.FixedSite := by
  intro p hp k i l x hx w hw z
  exact (d.periodic_limit hp k i l (d.movedRoot hx hw z) z).congr'
    ((d.recenter_exact hp hx hw i l z).mono fun _ h => h.symm)

end
end ConformalPhi4.Limit
