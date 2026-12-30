import ConformalPhi4.Point.MovingDensity

/-! 无源剩余深度为零时，在当前锚块附近读取裸场。即使每层的覆盖
不止一个块，移去的收集修正也不会改变单点读数。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Polymer Extraction Ins Dynamics FSp
local instance (priority := high) mvDecEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2900000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m B C : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {X : Finset Blk} {w v : Sequence} {k l : Data A} {y : Blk}
  {n : ℕ} {z : E3} {F : Dynamics.Frame A g m C B}
  (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

include room rt he hc in
theorem SameMark.read (h : SameMark A g m n v w) (hw : BeforeShift A {y} w k)
    (hv : BeforeShift A {y} v l) (hX : IsPoly P.L 0 X) (hy : y ∈ X)
    {H : Sm} (hH : Confined X H) {j : E3 → ℝ} (hj : Located X j) :
    Volume.combined A g m n 0 X H j k =
      Limit.terminal A g m n (Limit.move A H (Limit.contact A g m n X l)) := by
  have ht := (unit_before room.toRoom hc n hX).shift hH hX.2
  have hp := eval_pair room rt he hc n 0 ht (hw.shift hH hX.2) hj
  have hs := eval_one room rt he hc n 0 ((join_before room.toRoom hc n hX hw).shift hH hX.2) hj
  have hu := eval_one room rt he hc n 0 ((join_before room.toRoom hc n hX hv).shift hH hX.2) hj
  refine Evaluates.eq rt hc (hp.add hs) hu ?_
  obtain ⟨b,hb⟩ := hv.bound
  filter_upwards [h,hb] with a ha hb _ φ hφ
  have hv₁ : At (residue a y) (atField (shifted hH.compact v a) φ) := by
    intro Y hY
    rw [atField,shifted,hb.2 y (mem_singleton_self _) Y hY]
    rfl
  have hv₂ : At (residue a y) (atField (shifted hH.compact (unitSeed A g m n X) a) φ) := by
    intro Y hY
    rw [atField,shifted,unit_carries A g m n X y hy Y hY]
    rfl
  have hv₃ := split_pair A g m n hH φ j v (a := a)
  have hh : φ + wrap a hH.compact ∈ periodicSet a :=
    fun x z => congrArg₂ (· + ·) (hφ x z) (wrap_periodic hH.compact x z)
  rw [density₂,pair_zero _ _ hv₂ hv₁ (adj_refl _),mul_zero,zero_add,ha _ hh] at hv₃
  exact (split_pair A g m n hH φ j w (a := a)).symm.trans hv₃

end
end ConformalPhi4.Volume

namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 3200000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {f : Test} {n r : ℕ} {γ : ℕ → Measure Sm}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P} {ν : Law}
  {y : Blk} {z : E3} {x : R3}

def localReading (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (x : R3) (f : Test) (v : Data A) :=
  (EndPoint.terminal A g m n (Initial.translate A (Initial.offset A n f)
    (EndPoint.contact A g m n (Initial.boxAt x r) v))).re / MobileSource.den A g m n 0 r x f

lemma linear_at (A : D.Dynamics P ε) (g m : ℝ) (hz : z ∈ cube y.pos) (φ : Sm) :
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ
    wickData A g m 0 y z .linear {y} ψ * Complex.exp (potentialAt A g m 0 {y} ψ) =
      ((φ:E3 → ℝ) z : ℂ) := by
  intro ψ
  have he : Wick.evaluate (Wick.anchor y) z ψ = (φ:E3 → ℝ) z := by
    rw [Wick.evaluate,trace_restrictSmooth _ _ _ hz,
      show (zeroIndex 2).val = 0 from rfl,pa_zero]
  rw [wickData,Wick.at_anchor,Wick.mark,potentialAt,mul_assoc,← Complex.exp_add,
    neg_add_cancel,Complex.exp_zero,mul_one,Wick.poly,he]
  rfl

theorem moving_read (d : WardCase F U ν) (u : MovingPath F y z) (hf : HasCompactSupport f)
    (hr : Encloses (Initial.boxAt x r) f) (hy : Initial.anchorAt P.L y n ∈ Initial.boxAt x r) :
    localReading A g m n r x f (u.v n).value.val =
      onePoint (d.data.gaussian n 0) (weightAt D (scalingDimension ε) g m P.L n 0 f) id z := by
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
  have law := d.data.law n 0
  have hint (q) : Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n 0 f q φ *
      V φ) (d.data.gaussian n 0 q) := by
    simpa only [powers,pow_one,pow_zero,mul_one,V] using
      powers_int P.odd.pos (dim_lower A) d.positive (law q) hf m 1 0 z z
  have hX := Initial.boxAt_poly P.odd.pos x r
  have h₁ := box_inserted_limit hs hi F.critical d.positive law hf hX hr hk hoff heval hint
  have hr' := Initial.H_shift D (dim_lower A) P.L1.le n f
  have hH : Confined (Initial.boxAt x r) (Initial.offset A n f) := confined_shift A hr hr'
  obtain ⟨w,hw,heq⟩ := moving_before room he u p hk (rep_eq v) n
  have hb := bare_before room he F.critical hk (mem_singleton_self _) n
  rw [show Volume.regionAt P.L {y} n = {Initial.anchorAt P.L y n} from Initial.anchor_region ..] at hb
  have hh := heq.read room rt he F.critical hb hw hX hy hH (located_test hf hr)
  refine Eq.trans ?_ h₁.limUnder_eq.symm
  rw [← combined_inserted,hh,Complex.re_ofReal_mul,transform,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

end
end ConformalPhi4.Limit
