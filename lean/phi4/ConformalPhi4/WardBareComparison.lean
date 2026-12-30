import ConformalPhi4.WardContactComparison
import ConformalPhi4.Limit.Defect

/-! Identification of the unprojected odd, even and paired bare observables in the volume limit. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics
set_option maxHeartbeats 2400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}

lemma bare_series (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (B : Finset Blk)
    (f : Test) (H : Sm) (k : Data A) :
    inserted A g m n l B f H k =
      (Real.exp (variance D (scalingDimension ε) P.L n l f / 2) : ℂ) *
        Volume.combined A g m n l B H (f ∘ euclid) (propagate A g m 0 0 k n) := by
  simp only [inserted,Volume.combined,series,collision,run,unitData]
  rw [add_right_comm]; rfl

lemma bare_quotient (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (f : Test) (k : Data A) :
    Frame.insertionValue A g m n l r f k =
      (inserted A g m n l (blocks r) f (offset A n f) k).re / laplace A g m n l r f -
        Frame.finalValue A g m n l 0 (Initial.propagate A g m 0 0 k n) := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have he : Initial.offset A n f = offset A n f := by
    apply Subtype.ext
    funext x
    exact (Initial.H_shift D (Initial.dim_lower A) P.L1.le n f x).trans
      (H_shift D (dim_lower A) P.L1.le n f x).symm
  rw [bare_series,Complex.re_ofReal_mul,laplace,transform,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp only [Frame.insertionValue,Frame.SourcePath.den,Initial.run_limit,Initial.seed,
    he,propagated_eq,pair_eq_series,price_eq,Volume.combined,Complex.add_re]
  rfl

end
end ConformalPhi4.Limit

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) vacuEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

include room rt he hc in
theorem zero_series (n l : ℕ) (hb : IsPoly P.L 0 B) (hw : BeforeShift A C w k) :
    series A g m n l 0 (Limit.unitMark A g m n B) k +
      Limit.terminal A g m (n+l) (propagate A g m n 0 (Limit.contact A g m n B k) l) =
    Limit.terminal A g m (n+l) (propagate A g m n 0 k l) := by
  have hu := unit_before room.toRoom hc n hb
  have ht := join_before room.toRoom hc n hb hw
  have h₁ := eval_pair room rt he hc n l hu.fits hw.fits (located_zero _)
  have h₂ := eval_one room rt he hc n l ht.fits (located_zero _)
  have h₃ := eval_one room rt he hc n l hw.fits (located_zero _)
  exact Evaluates.eq rt hc (h₁.add h₂) h₃
    (Eventually.of_forall fun _ _ φ _ => (density_collect A g m n B 0 w φ).symm)

lemma gainAll_zero (A : D.Dynamics P ε) (q l : ℕ) : gainAll A q l 0 = 1 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [gainAll,gain_zero,next_zero,ih,one_mul]

include room rt he hc in
theorem vacuum_unit (n l : ℕ) (hb : IsPoly P.L 0 B) :
    Limit.terminal A g m (n+l) (propagate A g m n 0 (Limit.unitMark A g m n B) l) = 1 := by
  have hu := (unit_before room.toRoom hc n hb).fits
  refine Evaluates.eq rt hc (eval_one room rt he hc n l hu (located_zero _))
    (f' := fun a _ => density₀ a A g m n) ?_ (Eventually.of_forall fun a _ φ _ =>
      congrFun (density_unit0 A g m n B) φ)
  refine ⟨fun _ => 1,tendsto_const_nhds,?_⟩
  filter_upwards [eventually_ge_atTop 26] with q hq
  rw [gainAll_zero,one_mul,mul_one]
  exact route₀ hc (by omega) room.triple he n l

include room rt he hc in
theorem bare_vacuum {u : Family A} (hu : Input A P.κ {y} u) (n l r : ℕ) :
    (Limit.inserted A g m n l (Limit.blocks r) 0 (Limit.offset A n 0) (values u)).re /
      Limit.laplace A g m n l r 0 =
      Frame.finalValue A g m n l 0 (Initial.propagate A g m 0 0 (values u) n) := by
  have hw := bare_before room he hc hu (mem_singleton_self _) n
  have hb := Limit.blocks_poly P.odd.pos r
  have h := zero_series room rt he hc n l hb hw
  have h₁ := vacuum_unit room rt he hc n l hb
  have hz : Limit.offset A n 0 = 0 := by
    apply Subtype.ext
    funext x
    change (Limit.offset A n 0 : E3 → ℝ) x = 0
    rw [Limit.H_shift D (Limit.dim_lower A) P.L1.le n 0 x]
    simp
  have hmove (v : Data A) : Limit.move A 0 v = v := by funext X φ; simp [Limit.move]
  rw [Limit.bare_series,Complex.re_ofReal_mul,Limit.laplace,Limit.transform,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp only [Limit.run,combined,unitData,show (0:Limit.Test) ∘ euclid = (0:E3 → ℝ) from rfl,
    hz,hmove,h,h₁,Complex.one_re,div_one,price_eq,propagated_eq]
end
end ConformalPhi4.Volume

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics
set_option maxHeartbeats 3100000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ} {γ : ℕ → Measure Sm}
  {y : Blk} {X : Finset Blk} {F : Dynamics.Frame A g m C B} {U : PairPlan P}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
  (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε)
  (hc : A.Critical g m) (hg : 0 < g)
  (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))
  (hf : HasCompactSupport f) (hr : Encloses (blocks r) f)
open Frame

include room rt he hs hi hc hg law hf hr in
theorem point_quotient (hy : y.lev = 0) {k : A.V y}
    (hX : ∀ Y, Y ≠ X → k.val Y = fun _ => 0)
    {G : Sm → ℝ} (ho : ∀ φ : Sm, k.val X (restrictSmooth A.S.rg.σ A.S.rg.hσ X φ) *
      Complex.exp (potentialAt A g m 0 X (restrictSmooth A.S.rg.σ A.S.rg.hσ X φ)) = (G φ:ℂ))
    (hg' : ∀ q, Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n l f q φ * G φ) (γ q))
    (hz : ∀ q, Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n l 0 q φ * G φ) (γ q)) :
    insertionValue A g m n l r f k.val =
      localLimit γ (weightAt D (scalingDimension ε) g m P.L n l f) G -
      localLimit γ (weightAt D (scalingDimension ε) g m P.L n l 0) G := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have hk := rep_input hy k
  have hv : values (A.representative k) = k.val := rep_eq _
  have hX' (Y) (hn : ¬Y ⊆ X) (φ) : values (A.representative k) Y φ = 0 := by
    rw [hv,hX _ (fun e => hn (e.symm ▸ subset_rfl))]
  have ho' (φ : Sm) : observable A g m X (values (A.representative k)) φ = (G φ:ℂ) := by
    rw [hv,observable,sum_eq_single_of_mem X (mem_powerset.mpr subset_rfl)]
    · exact ho φ
    intro Y _ hY
    simp only [hX Y hY,zero_mul]
  have hn : Encloses (blocks r) 0 := by simp [Encloses]
  have h₀ : HasCompactSupport (0 : Test) := by simp [HasCompactSupport]
  have h₁ := inserted_limit hs hi hc hg law hf hr hk hX' ho' hg'
  have h₂ := inserted_limit hs hi hc hg law h₀ hn hk hX' ho' hz
  rw [localLimit,localLimit,h₁.limUnder_eq,h₂.limUnder_eq,
    bare_vacuum room rt he hc hk n l r,hv]
  exact bare_quotient A g m n l r f k.val

include hs hi hc hg law hf hr in
theorem odd_quotient (ctx : F.Context U) (x : R3) :
    let z := (P.L:ℝ)^n • x.ofLp
    derivativePoint A g m r f n l x = localLimit γ (weightAt D (scalingDimension ε) g m P.L n l f)
      (fun φ => Ward1.v1 g m (D.P (scalingDimension ε) 0 1 0) ((φ:E3 → ℝ) z)) := by
  intro z
  let y := bareAnchor P.L n x
  let c := variance₀ A
  let V := fun φ : Sm => Ward1.v1 g m c ((φ:E3 → ℝ) z)
  have hz : z ∈ cube y.pos := bare_cube P.L n x
  obtain ⟨v,hv,_⟩ := F.derivative_input (y := y) rfl hz
  have hk := rep_input (x := y) rfl v.val
  have hval : values (A.representative v.val) = derivativeData A g m y z := (rep_eq _).trans hv
  have hoff (X) (h : ¬ X ⊆ {y}) (φ) : values (A.representative v.val) X φ = 0 := by
    have hX : X ≠ {y} := fun e => h (e.symm ▸ subset_rfl)
    rw [hval,derivativeData,pin_off _ hX]
  have heval (φ : Sm) : observable A g m {y} (values (A.representative v.val)) φ = (V φ:ℂ) := by
    rw [hval,observable,sum_eq_single_of_mem {y} (mem_powerset.mpr subset_rfl)]
    · exact Frame.derivative_eval A g m y hz φ
    intro Y _ hY
    simp only [derivativeData,pin_off _ hY,zero_mul]
  have hint (q) : Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n l f q φ *
      V φ) (γ q) := by
    have h (i : ℕ) := powers_int P.odd.pos (dim_lower A) hg (law q) hf m i 0 z z
    refine (((h 3).const_mul (4*g)).add ((h 1).const_mul (2*m-12*g*c))).congr ?_
    filter_upwards with φ
    simp only [powers,Pi.add_apply,V,Ward1.v1]; ring
  have h₁ := inserted_limit hs hi hc hg law hf hr hk hoff heval hint
  rw [hval] at h₁
  rw [derivativePoint,bare_quotient,ctx.derivative_subtraction,sub_zero,← bare_variance A]
  exact h₁.limUnder_eq.symm

end
end ConformalPhi4.Limit

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics
set_option maxHeartbeats 3100000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ} {γ : ℕ → Measure Sm}
  {y : Blk} {X : Finset Blk} {F : Dynamics.Frame A g m C B} {U : PairPlan P}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
  (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε)
  (hc : A.Critical g m) (hg : 0 < g)
  (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))
  (hf : HasCompactSupport f) (hr : Encloses (blocks r) f)
open Frame

local notation "δ" => scalingDimension ε
variable (hd : DegreeSix γ (weightAt D (scalingDimension ε) g m P.L n l f))
    (hd₀ : DegreeSix γ (weightAt D (scalingDimension ε) g m P.L n l 0))

include room rt he hs hi hc hg law hf hr hd hd₀ F in
theorem even_quotient (x : R3) :
    evenPoint A g m r f n l x =
      (actual D δ g m P.L n l γ f).N (barePoint ((P.L:ℝ)^n) x) := by
  let z := (P.L:ℝ)^n • x.ofLp
  let y := bareAnchor P.L n x
  let c := variance₀ A
  let G := fun φ : Sm => Ward1.NN δ g m c ((φ:E3 → ℝ) z)
  have hz : z ∈ cube y.pos := bare_cube P.L n x
  obtain ⟨v,hv,_⟩ := F.even_input (y := y) rfl hz
  have hX (Y : Finset Blk) (hY : Y ≠ {y}) : v.val.val Y = fun _ => 0 := by
    rw [hv]; funext ψ
    simp only [evenData,wickData,Pi.add_apply,Pi.smul_apply,Wick.off hY,smul_zero,add_zero]
  have ho (φ : Sm) : v.val.val {y} (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ) *
      Complex.exp (potentialAt A g m 0 {y} (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ)) = (G φ:ℂ) := by
    rw [hv]; exact Frame.even_eval A g m y hz φ
  have h := point_quotient room rt he hs hi hc hg law hf hr (y := y) rfl
    (k := v.val) hX ho (fun q => (hd.transport δ g m c).1 q z z)
      (fun q => (hd₀.transport δ g m c).1 q z z)
  rw [hv] at h
  rw [actual,← bare_variance A]
  exact h

include room rt he hs hi hc hg law hf hr hd hd₀ F in
theorem pair_quotient (x t : R3) (ht : ‖t‖ < 1) :
    let z := barePoint ((P.L:ℝ)^n) x
    pairPoint A g m r f t n l x = (actual D δ g m P.L n l γ f).Q (z,z-t.ofLp) := by
  intro z
  let y := bareAnchor P.L n x
  let y' := partner P.L n x t
  let c := variance₀ A
  let G := atPair (pairPoly g m c) z (z-t.ofLp)
  have hz : z ∈ cube y.pos := bare_cube P.L n x
  have hz' : z-t.ofLp ∈ cube y'.pos := partner_cube P n x t
  obtain ⟨v,hv,_⟩ := F.pair_bare_input n x t ht
  have hX (Y : Finset Blk) (hY : Y ≠ {y,y'}) : v.val.val Y = fun _ => 0 := by
    rw [hv,pairBare,twoData]; exact pin_off _ hY
  have ho (φ : Sm) : v.val.val {y,y'} (restrictSmooth A.S.rg.σ A.S.rg.hσ {y,y'} φ) *
      Complex.exp (potentialAt A g m 0 {y,y'} (restrictSmooth A.S.rg.σ A.S.rg.hσ {y,y'} φ)) = (G φ:ℂ) := by
    rw [hv]; exact Frame.two_eval A g m y y' hz hz' φ
  have h := point_quotient room rt he hs hi hc hg law hf hr (y := y) rfl
    (k := v.val) hX ho (fun q => (hd.pair g m c).1 q z (z-t.ofLp))
      (fun q => (hd₀.pair g m c).1 q z (z-t.ofLp))
  rw [hv] at h
  rw [actual,← bare_variance A]
  exact h

end
end ConformalPhi4.Limit

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics
set_option maxHeartbeats 3100000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ} {γ : ℕ → Measure Sm}
  {y : Blk} {X : Finset Blk} {F : Dynamics.Frame A g m C B} {U : PairPlan P}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
  (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε)
  (hc : A.Critical g m) (hg : 0 < g)
  (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))
  (hf : HasCompactSupport f) (hr : Encloses (blocks r) f)
open Frame

variable (hd : DegreeSix γ (weightAt D (scalingDimension ε) g m P.L n l f))
    (hd₀ : DegreeSix γ (weightAt D (scalingDimension ε) g m P.L n l 0))

include room rt he hs hi hc hg law hf hr hd hd₀ F in
theorem defect_quotient (x : R3) :
    defectResponse A g m r f n l x =
      defectPoint D ((P.L:ℝ)^n) (actual D (scalingDimension ε) g m P.L n l γ f) x /
        ((P.L:ℝ)^3)^n := by
  have hL := zero_lt_one.trans P.L1
  let z := barePoint ((P.L:ℝ)^n) x
  let a := actual D (scalingDimension ε) g m P.L n l γ f
  have heq (y) : D.u (euclid (z-y)) * pairPoint A g m r f (euclid (z-y)) n l x =
      D.u (euclid (z-y)) * a.Q (z,y) := by
    by_cases h : 1 ≤ ‖euclid (z-y)‖
    · rw [D.u_support _ h,zero_mul,zero_mul]
    have hq : pairPoint A g m r f (euclid (z-y)) n l x =
        a.Q (z,z-(euclid (z-y)).ofLp) :=
      pair_quotient (F := F) room rt he hs hi hc hg law hf hr hd hd₀ x _ (lt_of_not_ge h)
    rw [hq,show (euclid (z-y)).ofLp = z-y from rfl,sub_sub_cancel]
  have hpow : ((P.L:ℝ)^n)^3 = ((P.L:ℝ)^3)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [defectPoint,hpow,mul_div_cancel_left₀ _ (by positivity),defectResponse,defect,
    even_quotient (F := F) room rt he hs hi hc hg law hf hr hd hd₀ x]
  exact congrArg (fun t : ℝ => a.N z + 1/2*t) (integral_congr_ae (Eventually.of_forall heq))

end
end ConformalPhi4.Limit

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics
set_option maxHeartbeats 3100000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ} {γ : ℕ → Measure Sm}
  {y : Blk} {X : Finset Blk} {F : Dynamics.Frame A g m C B} {U : PairPlan P}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
  (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε)
  (hc : A.Critical g m) (hg : 0 < g)
  (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))
  (hf : HasCompactSupport f) (hr : Encloses (blocks r) f)
open Frame

theorem direct_runs (ctx : F.Context U) (room : MarkRoom A) (rt : TerminalRoom A)
    (he : P.A*ε ≤ P.cL) (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε) (hg : 0 < g)
    (γ : ℕ → ℕ → ℕ → Measure Sm)
    (law : ∀ n l q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ n l q))
    (hd : ∀ n l (f : Test), HasCompactSupport f →
      DegreeSix (γ n l) (weightAt D (scalingDimension ε) g m P.L n l f))
    (hf : HasCompactSupport f) :
    let v := fun n l => actual D (scalingDimension ε) g m P.L n l (γ n l) f
    Abstract.Runs P.L (scalingDimension ε) true (fun i => rawRate C ^ i)
      (fun n l x => (v n l).V (barePoint ((P.L:ℝ)^n) x)) ∧
    Abstract.Runs P.L (scalingDimension ε) false (fun i => rawRate C ^ i)
      (fun n l x => defectPoint D ((P.L:ℝ)^n) (v n l) x / ((P.L:ℝ)^3)^n) := by
  intro v
  obtain ⟨r,hr,h₁,h₂⟩ := ctx.point_runs f hf
  have hV : derivativePoint A g m r f =
      fun n l x => (v n l).V (barePoint ((P.L:ℝ)^n) x) :=
    funext fun n => funext fun l => funext fun x =>
      odd_quotient hs hi F.critical hg (law n l) hf hr ctx x
  have hT : defectResponse A g m r f =
      fun n l x => defectPoint D ((P.L:ℝ)^n) (v n l) x / ((P.L:ℝ)^3)^n :=
    funext fun n => funext fun l => funext fun x =>
      defect_quotient (F := F) room rt he hs hi F.critical hg (law n l) hf hr (hd n l f hf)
        (hd n l 0 HasCompactSupport.zero) x
  rw [← hV,← hT]
  exact ⟨h₁,h₂⟩
end
end ConformalPhi4.Limit
