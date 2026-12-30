import ConformalPhi4.Volume.LimitInput
import ConformalPhi4.Volume.JetWindow

/-! Comparison with the complex-valued ratios used by the limit interface. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {X Y : Finset Blk}
open scoped ComplexConjugate

theorem bulk_real (hc : A.Critical g m) (n : ℕ) (X : Finset Blk) (φ : Sm) :
    ((evalData A (A.bulkInput g m n) X φ).re : ℂ) = evalData A (A.bulkInput g m n) X φ := by
  let u := A.input g m n
  let p : CPar := ⟨30,0,A.S.rg.σ,0,0,le_rfl,le_rfl,le_rfl,le_rfl⟩
  let w := fun i x => (u.w.rep i (WithLp.toLp 2 x)).re
  have hr := A.S.rg.real_input (A.path g m n)
  have hw (i) : u.w.rep i =ᵐ[volume] fun z => (w i z.ofLp:ℂ) := by
    filter_upwards [hr.2.2.1 i] with z hz
    exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)).symm
  have h := localQV_ofReal p (j := 0) P.odd A.S.rg.hσ X
    ⟨A.J.D.C,w 0,w 1,w 2⟩ u.w (hw 0) (hw 1) (hw 2) (quartic A g m n) (massTerm A g m n) φ
  rw [lv_zero] at h
  have hR (ψ) : (u.R X ψ).im = 0 := by
    by_cases hh : IsPoly P.L 0 X
    · exact hr.2.2.2 X hh _
    exact congrArg Complex.im ((hc.adm n).support X hh ψ)
  apply Complex.conj_eq_iff_re.mp
  apply Complex.conj_eq_iff_im.mpr
  unfold evalData Dynamics.bulkInput stepInputK
  rw [Complex.add_im,← quartic_eq,← massTerm_eq]
  erw [h,Complex.ofReal_im,zero_add]
  exact hR _

def plainOut (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (X : Finset Blk) (φ : Sm) :=
  Ins.gOut (Tch P.L) (window r)
    (fun x => Complex.exp (-evalData A (Limit.potentialAt A g m n) {x} φ))
    (fun Y => evalData A (A.bulkInput g m n) Y φ) X

theorem plainOut_eq (hc : A.Critical g m) (n r : ℕ) (X : Finset Blk) (f : Sm) (t : ℝ) :
    plainOut A g m n r X (t • f) =
      (outsideGas (Tch P.L) (window r) (fun l => vPath A g m n f l t)
        (fun Y => plainPath A g m n f Y t) X : ℂ) := by
  have hv (l) : evalData A (Limit.potentialAt A g m n) {l} (t • f) = (vPath A g m n f l t:ℂ) := by
    unfold evalData Limit.potentialAt
    rw [← quartic_eq,← massTerm_eq,potential_wc]; rfl
  simp only [plainOut,hv,outsideGas,Ins.gOut,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_prod,Complex.ofReal_exp,Complex.ofReal_neg,plainPath,bulk_real hc]

theorem box_line (hc : A.Critical g m) (n r : ℕ) (X : Finset Blk) (f : Sm) :
    (fun t : ℝ => Limit.boxRatio A g m n X r (t • f)) = plainLine A g m n f (window r) X := by
  funext t
  change plainOut A g m n r X _ / plainOut A g m n r ∅ _ = _
  rw [plainOut_eq hc,plainOut_eq hc,plainLine,lineRatio,endRatio,Complex.ofReal_div]

theorem out_zero (hc : A.Critical g m) (n r : ℕ) (X : Finset Blk) :
    plainOut A g m n r X 0 = (outsideGas (Tch P.L) (window r)
      (fun _ => zeroV A g m n) (plainK A g m n) X : ℂ) := by
  have h := plainOut_eq hc n r X 0 0
  have hv (l) : vPath A g m n 0 l 0 = zeroV A g m n := by
    simp only [vPath,zero_mul,setIntegral_const,Measure.real,cb_vol,ENNReal.toReal_one,one_smul]
    rfl
  simp only [zero_smul,hv,plainPath,evalData,map_zero] at h
  exact h

theorem box_zero (hc : A.Critical g m) (n r : ℕ) (X : Finset Blk) :
    Limit.boxRatio A g m n X r 0 = (plainRatio A g m n (window r) X : ℂ) := by
  change plainOut A g m n r X 0 / plainOut A g m n r ∅ 0 = _
  rw [out_zero hc,out_zero hc,plainRatio,endRatio,Complex.ofReal_div]

theorem box_limit (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ) (hx : Limit.Layer X) :
    Tendsto (fun r => Limit.boxRatio A g m n X r 0) atTop (𝓝 (rInfinite A g m n X : ℂ)) := by
  simp only [box_zero hc]
  exact (Complex.continuous_ofReal.tendsto _).comp (window_limit room hc n hx)

theorem hole_eq (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ) (hx : Limit.Layer X) :
    Limit.hole A g m n X = (rInfinite A g m n X:ℂ) := (box_limit room hc n hx).limUnder_eq

end
end ConformalPhi4.Volume
