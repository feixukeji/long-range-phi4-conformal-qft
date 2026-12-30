import ConformalPhi4.Point.MovingAmplitude

/-! 移动标记进入中心块后，可用所有平移探针检验。这里对探针的
位置不作任何限制，故需保留分离对与收集项之和。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Polymer Extraction Ins Dynamics FSp
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m B C : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {X Y Z : Finset Blk} {w v : Sequence} {k l : Data A} {y : Blk}
  {n : ℕ} {z : E3} {F : Dynamics.Frame A g m C B}
  (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

include room rt he hc in
theorem SameMark.remaining (h : SameMark A g m n v w) (hw : BeforeShift A X w k)
    (hv : BeforeShift A Y v l) (i : ℕ) :
    Frame.finalValue A g m n i 0 l = Frame.finalValue A g m n i 0 k := by
  rw [price_eq,price_eq]
  exact congrArg Complex.re (Evaluates.eq rt hc
    (eval_one room rt he hc n i hv.fits (located_zero _))
    (eval_one room rt he hc n i hw.fits (located_zero _)) h)

include room rt he hc in
theorem SameMark.probe (h : SameMark A g m n v w) (hw : BeforeShift A X w k)
    (hv : BeforeShift A Y v l) (hZ : IsPoly P.L 0 Z)
    {H : Sm} (hH : Confined Z H) {j : E3 → ℝ} (hj : Located Z j) (i : ℕ) :
    Volume.combined A g m n i Z H j l = Volume.combined A g m n i Z H j k := by
  have ht := (unit_before room.toRoom hc n hZ).shift hH hZ.2
  have hp {B : Finset Blk} {p : Data A} {u : Sequence} (hu : BeforeShift A B u p) :=
    (eval_pair room rt he hc n i ht (hu.shift hH hZ.2) hj).add
      (eval_one room rt he hc n i ((join_before room.toRoom hc n hZ hu).shift hH hZ.2) hj)
  refine Evaluates.eq rt hc (hp hv) (hp hw) ?_
  filter_upwards [h] with a ha _ φ hφ
  have hh : φ + wrap a hH.compact ∈ periodicSet a :=
    fun x z => congrArg₂ (· + ·) (hφ x z) (wrap_periodic hH.compact x z)
  exact (split_pair A g m n hH φ j v (a := a)).symm.trans
    ((congrArg (_ * ·) (ha _ hh)).trans (split_pair A g m n hH φ j w (a := a)))

end
end ConformalPhi4.Volume

namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 3200000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {f : Test} {n r : ℕ}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P} {ν : Law}
  {y : Blk} {z : E3} {x : R3}

theorem moving_at (d : WardCase F U ν) (u : MovingPath F y z) (hf : HasCompactSupport f)
    (hr : Encloses (Initial.boxAt x r) f) (l : ℕ) (w : A.RealV)
    (hw : w.val.val = (u.v n).value.val) :
    MobileSource.reading A g m n l r x f w =
      onePoint (d.data.gaussian n l) (weightAt D (scalingDimension ε) g m P.L n l f) id z := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨room,rt,he,hs,hi,_⟩ := d.ready
  let v : A.V y := (u.site 0).mark
  let p := A.representative v
  have hk : Volume.Input A P.κ {y} p := rep_input (u.site 0).lev v
  have hv : values p = wickData A g m 0 y z .linear := (rep_eq v).trans (u.site 0).value
  have hoff (X) (h : ¬ X ⊆ {y}) (φ) : values p X φ = 0 := by
    rw [hv,wickData,Wick.off (show X ≠ {y} from fun e => h (e.symm ▸ subset_rfl))]
  let V := fun φ : Sm => (φ:E3 → ℝ) z
  have heval (φ : Sm) : observable A g m {y} (values p) φ = (V φ:ℂ) := by
    rw [hv,observable,sum_eq_single_of_mem {y} (mem_powerset.mpr subset_rfl)]
    · exact linear_at A g m (y := y) (z := z) (u.site 0).inside φ
    intro Y _ hY
    simp only [wickData,Wick.off hY,zero_mul]
  have law := d.data.law n l
  have hint (q) : Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n l f q φ *
      V φ) (d.data.gaussian n l q) := by
    simpa only [powers,pow_one,pow_zero,mul_one,V] using
      powers_int P.odd.pos (dim_lower A) d.positive (law q) hf m 1 0 z z
  have hb := Initial.boxAt_poly P.odd.pos x r
  have h₁ := box_inserted_limit hs hi F.critical d.positive law hf hb hr hk hoff heval hint
  have hH : Confined (Initial.boxAt x r) (Initial.offset A n f) :=
    fun _ hx => hr _ (Initial.H_support D (Initial.dim_lower A) P.L1.le n f hx)
  obtain ⟨v',hv',heq⟩ := moving_before room he u p hk (rep_eq v) n
  rw [← hw] at hv'
  have hu := bare_before room he F.critical hk (mem_singleton_self _) n
  have hq := heq.probe room rt he F.critical hu hv' hb hH (located_test hf hr) l
  have h₀ := drop_shift_series room rt he F.critical n l hb hH (located_test hf hr) hv'
  have hz := heq.remaining room rt he F.critical hu hv' l
  obtain ⟨t,et,ht,bt⟩ := F.wick_spare (y := y) (z := z) (u.site 0).lev (u.site 0).inside .linear 0
  have hzero : Frame.finalValue A g m n l 0 w.val.val = 0 := by
    rw [hz,hv,← et,← propagated_eq]
    exact d.ctx.odd_subtraction (u.site 0).lev bt ht _ _
  refine Eq.trans ?_ h₁.limUnder_eq.symm
  rw [bare_series,← hq,Complex.re_ofReal_mul,mobile_transform,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [MobileSource.reading,hzero,sub_zero]
  simp only [mobilePair,pair_eq_series,price_eq,Volume.combined,unitData,Complex.add_re,h₀]
  rfl

end
end ConformalPhi4.Limit
