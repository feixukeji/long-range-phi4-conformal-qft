import ConformalPhi4.Volume.SharedPlans
import ConformalPhi4.Volume.ShiftLimit
import ConformalPhi4.WardPrefixLaws
import ConformalPhi4.WardPointFamily

/-! Continuation after changing representatives. Insert the same source in the two equal finite densities before passing to the limit. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) comparisonEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

lemma propagated_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Data A) (l : ℕ) :
    Initial.propagate A g m n j w l = propagate A g m n j w l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Initial.propagate,propagate,ih]; rfl

lemma price_eq (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (j : E3 → ℝ) (w : Data A) :
    Frame.finalValue A g m n l j w =
      (Limit.terminal A g m (n+l) (propagate A g m n j w l)).re := by
  rw [Frame.finalValue,propagated_eq]; rfl

lemma pair_eq_series (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (j : E3 → ℝ) (w u : Data A) :
    Frame.pairRead A g m n l j w u = series A g m n l j w u := by
  induction l generalizing n j w u with
  | zero => rw [Frame.pairRead,series,range_zero,sum_empty,add_zero]; rfl
  | succ l ih =>
    rw [Frame.pairRead,series_step,ih,propagated_eq]; rfl

include room he hc in
lemma anchored_before (hy : y.lev = 0) (v : A.V y) :
    ∃ w : Sequence, BeforeShift A {y} w v.val := by
  have h := bare_before room he hc (rep_input hy v) (mem_singleton_self y) 0
  have hv : values (A.representative v) = v.val := rep_eq v
  rw [hv] at h
  exact ⟨_,h⟩

lemma density_unit (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (j : E3 → ℝ) (φ : Sm) :
    density₁ a A g m n j (unitSeed A g m n B a) φ =
      Complex.exp (FluctuationLaw.smearSource j φ : ℂ) * density₀ a A g m n φ := by
  rw [density₁,← unit_at A g m n φ B,unit]; rfl

lemma density_collect (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (j : E3 → ℝ) (w : Sequence) (φ : Sm) :
    density₁ a A g m n j (w a) φ =
      density₂ a A g m n j (unitSeed A g m n B a) (w a) φ +
        density₁ a A g m n j (joinSeed A g m n B w a) φ := by
  rw [density₁,Marked,contact_split adj_refl (fun _ _ => adj_symm) (subset_univ (project a B)),
    unit_at,density₂,density₁,mul_add]
  rfl

lemma density_comm (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ)
    (w u : Activities a) (φ : Sm) :
    density₂ a A g m n j w u φ = density₂ a A g m n j u w φ := by
  rw [density₂,density₂,Pair,Pair,Fill.pair_comm (fun _ _ => adj_symm)]

lemma carry_join (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (hw : Carries (w a) C) : Carries (joinSeed A g m n B w a) C := by
  intro y hy X hx
  funext φ
  unfold joinSeed joinAt
  refine sum_eq_zero fun Y hY => ?_
  have h := hw y hy Y (fun h => hx (mem_powerset.mp hY h))
  simp [atField,h]

include room hc in
lemma join_other (n : ℕ) (hb : IsPoly P.L 0 B) (hw : BeforeShift A C w k) :
    BeforeShift A C (joinSeed A g m n B w) (Limit.contact A g m n B k) := by
  have h := join_before room.toRoom hc n hb hw
  obtain ⟨b,hb'⟩ := h.bound
  obtain ⟨_,ha⟩ := hw.bound
  refine ⟨hw.poly,h.read,h.valid,⟨b,?_⟩,h.localEq⟩
  filter_upwards [hb',ha] with a hh h' _ using ⟨hh.1,carry_join A g m n B h'.2⟩

end
end ConformalPhi4.Volume

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) readComparisonEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

abbrev Integrands := ∀ a : ℕ, [NeZero a] → Sm → ℂ

def Evaluates (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (j : E3 → ℝ) (f : Integrands) (x : ℂ) :=
  ∃ p : ℕ → ℂ, Tendsto p atTop (𝓝 x) ∧ ∀ᶠ q in atTop,
    Route A q l (f (sideAt P.L q l)) (gainAll A q l j * vacAll A g m q n l * p q)

def readOne (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Sequence) : Integrands :=
  fun a _ => density₁ a A g m n j (w a)

def readPair (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w u : Sequence) : Integrands :=
  fun a _ => density₂ a A g m n j (w a) (u a)

variable {n l : ℕ} {f f' : Integrands} {z z' : ℂ}

theorem Evaluates.add (h : Evaluates A g m n l j f z) (h' : Evaluates A g m n l j f' z') :
    Evaluates A g m n l j (fun a _ φ => f a φ + f' a φ) (z+z') := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,h'⟩ := h'
  refine ⟨fun t => p t + q t,hp.add hq,?_⟩
  filter_upwards [h,h'] with t ht ht'
  rw [mul_add]; exact ht.add ht'

lemma gainAll_ne (A : D.Dynamics P ε) (q l : ℕ) (j : E3 → ℝ) : gainAll A q l j ≠ 0 := by
  induction l generalizing j with
  | zero => rw [gainAll]; exact one_ne_zero
  | succ l ih => rw [gainAll]; exact mul_ne_zero (Complex.exp_ne_zero _) (ih _)

include rt hc in
theorem Evaluates.eq (h : Evaluates A g m n l j f z) (h' : Evaluates A g m n l j f' z')
    (heq : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a, f a φ = f' a φ) : z = z' := by
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,h'⟩ := h'
  refine tendsto_nhds_unique (hp.congr' ?_) hq
  filter_upwards [h,h',ht.eventually heq,eventually_ge_atTop 26] with t h₁ h₂ ht' ht₀
  have h₃ := (h₁.congr (G := f' (sideAt P.L t l)) ht').value.symm.trans h₂.value
  exact mul_left_cancel₀ (mul_ne_zero (gainAll_ne _ _ _ _) (vacAll_ne rt hc (by omega) _ _)) h₃

include room rt he hc in
theorem eval_one (n l : ℕ) (hw : Fits A B w k) (hj : Located B j) :
    Evaluates A g m n l j (readOne A g m n j w)
      (Limit.terminal A g m (n+l) (propagate A g m n j k l)) := by
  refine ⟨_,single_payoff room rt he hc n l hw hj,?_⟩
  filter_upwards [eventually_ge_atTop 26,hw.eventually_side l] with q hq hw'
  exact route₁ rt hc (by omega) room.triple he l n hw.poly hj hw'.1 hw'.2

include room rt he hc in
theorem eval_pair {u : Sequence} {k' : Data A} (n l : ℕ) (hw : Fits A B w k)
    (hu : Fits A C u k') (hj : Located B j) :
    Evaluates A g m n l j (readPair A g m n j w u) (series A g m n l j k k') := by
  refine ⟨_,pair_payoff room rt he hc n l hw hu hj,?_⟩
  filter_upwards [eventually_ge_atTop 26,hw.eventually_side l,hu.eventually_side l] with q hq h₁ h₂
  exact route₂ rt hc (by omega) room.triple he l n hw.poly hu.poly hj h₁.1 h₂.1 h₁.2 h₂.2
end
end ConformalPhi4.Volume

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) denseEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

variable {n l : ℕ}
open FSp

include room rt he hc in
theorem evaluate_collect (n l : ℕ) (hw : BeforeShift A B w k) (hC : IsPoly P.L 0 C) (hj : Located B j) :
    series A g m n l j k (Limit.unitMark A g m n C) +
      Limit.terminal A g m (n+l) (propagate A g m n j (Limit.contact A g m n C k) l) =
      Limit.terminal A g m (n+l) (propagate A g m n j k l) := by
  have hu := unit_before room.toRoom hc n hC
  have ht := join_other room hc n hC hw
  have h₁ := eval_pair room rt he hc n l hw.fits hu.fits hj
  have h₂ := eval_one room rt he hc n l ht.fits hj
  have h₃ := eval_one room rt he hc n l hw.fits hj
  refine Evaluates.eq rt hc (h₁.add h₂) h₃ (Eventually.of_forall fun a _ φ _ => ?_)
  exact (congrArg (· + _) (density_comm A g m n j (w a) (unitSeed A g m n C a) φ)).trans
    (density_collect A g m n C j w φ).symm

include room rt he hc in
theorem collects_all (n l : ℕ) (hj : Located {Δ₀} j) (hy : y.lev = 0)
    (Y : EndPoint.RealAt A y) (hY : Y.val.val = EndPoint.unitMark A g m n {y}) (u : A.RealV) :
    Frame.Collects g m n l j Y u := by
  obtain ⟨w,hw⟩ := anchored_before room he hc (y := Δ₀) rfl u.val
  have h := congrArg Complex.re (evaluate_collect room rt he hc n l hw (Wick.single_poly P.L hy) hj)
  rw [Complex.add_re] at h
  rw [Frame.Collects,Frame.pairValue,hY,pair_eq_series,price_eq,Frame.result,propagated_eq]
  exact h

lemma evaluate_zero (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (j : E3 → ℝ) :
    Evaluates A g m n l j (fun _ _ _ => 0) 0 := by
  refine ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun q => ?_⟩
  rw [mul_zero]
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Route]
    refine ⟨fun φ _ => integrable_zero _ _ _,?_⟩
    have h₀ : integrate P.L (scalingDimension ε) (shells A q l) (fun _ => (0:ℂ)) = 0 := by
      ext; simp [integrate]
    rw [h₀]; exact ih

include room rt he hc in
theorem touching (n l : ℕ) (hj : Located {Δ₀} j) (hy : y.lev = 0) (ht : Tch P.L Δ₀ y)
    (u : A.RealV) (v : EndPoint.RealAt A y) : Frame.pairValue g m n l j u v = 0 := by
  obtain ⟨w,hw⟩ := anchored_before room he hc (y := Δ₀) rfl u.val
  obtain ⟨w',hw'⟩ := anchored_before room he hc hy v.val
  have hp := eval_pair room rt he hc n l hw.fits hw'.fits hj
  have hz : series A g m n l j u.val.val v.val.val = 0 := by
    refine Evaluates.eq rt hc hp (evaluate_zero _ _ _ _ _ _) ?_
    obtain ⟨_,h₁⟩ := hw.bound
    obtain ⟨_,h₂⟩ := hw'.bound
    filter_upwards [h₁,h₂] with a h₁ h₂ _ φ _
    have h₃ : At (residue a Δ₀) (atField (w a) φ) := by
      intro X hx; rw [atField,h₁.2 _ (mem_singleton_self _) _ hx]; rfl
    have h₄ : At (residue a y) (atField (w' a) φ) := by
      intro X hx; rw [atField,h₂.2 _ (mem_singleton_self _) _ hx]; rfl
    have h₅ : Adj (residue a Δ₀) (residue a y) := adj_reduce
      ((tch_same P.odd.pos 0 Δ₀.pos y.pos).mp (by
        rwa [show (⟨0,y.pos⟩:Blk) = y from Blk.ext hy.symm rfl]))
    rw [readPair,density₂,pair_zero _ _ h₃ h₄ h₅, mul_zero]
  rw [Frame.pairValue,pair_eq_series,hz,Complex.zero_re]
end
end ConformalPhi4.Volume

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) presEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp FluctuationLaw

lemma density_unit0 (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) :
    density₁ a A g m n 0 (unitSeed A g m n B a) = density₀ a A g m n := by
  funext φ
  rw [density_unit]; simp [smearSource]

lemma gain_zero (A : D.Dynamics P ε) (a : ℕ) : gain a A 0 = 1 := by
  have hz : smearSource (0:E3 → ℝ) = 0 := by ext; simp [smearSource]
  simp [gain,hz,ProbabilityTheory.variance,ProbabilityTheory.evariance]

lemma next_zero (L : ℕ) (d : ℝ) : nextSource L d 0 = 0 := by ext; simp [nextSource]

lemma center_next (P : Plan N) : nextRegion P.L {Δ₀} = {Δ₀} := by
  rw [nextRegion,cover,image_singleton,image_singleton]; exact congrArg singleton (parent_origin P)

include room he hc in
lemma same_density (ha : 29 ≤ a) (n : ℕ) (B : Finset Blk) (hB : IsPoly P.L 0 B)
    (hu : Controlled (2*P.κ) (unitSeed A g m n B (a*P.L)))
    (hy : Carries (unitSeed A g m n B (a*P.L)) B)
    (j : E3 → ℝ) (φ : Sm) (hp : φ ∈ periodicSet a) :
    density₁ a A g m (n+1) j (seqOne A g m n 0 (unitSeed A g m n B) a) φ =
    density₁ a A g m (n+1) j (unitSeed A g m (n+1) (nextRegion P.L B) a) φ := by
  obtain ⟨x,hx⟩ := hB.1.1
  have hj := located_zero B
  have h₁ := density₁_step ha hc n room.triple he hp hu hj.1 (hy.source P.odd hj) (hy x hx)
  rw [density_unit0,density₀_step ha hc n room.triple he hp,gain_zero,one_mul,next_zero] at h₁
  have h₂ := mul_left_cancel₀ (show vacuum a A g m n ≠ 0 from Slice.total_ne _) h₁
  rw [density₁] at h₂
  simp only [smearSource,Pi.zero_apply,zero_mul,integral_zero,Complex.ofReal_zero,
    Complex.exp_zero,one_mul] at h₂
  rw [density_unit,density₁]
  exact congrArg (_ * ·) h₂.symm

include room rt he hc in
theorem preserves_all {C B : ℝ} (F : Frame A g m C B) (n l : ℕ) (hj : Located {Δ₀} j) :
    Frame.result A g m (n+1) l j (F.freeR n (F.unitR n)) =
    Frame.result A g m (n+1) l j (F.unitR (n+1)) := by
  have hb := Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)
  have hu := (unit_before room.toRoom hc n hb).fits
  have hv := hu.one room he hc n (located_zero _)
  have h := center_next P
  rw [h] at hv
  have h₁ := eval_one room rt he hc (n+1) l hv hj
  have h₂ := eval_one room rt he hc (n+1) l (unit_before room.toRoom hc (n+1) hb).fits hj
  have ht := hu.next_bound
  obtain ⟨_,ht⟩ := ht
  have hh := Evaluates.eq rt hc h₁ h₂ (by
    filter_upwards [ht,eventually_ge_atTop 29] with a ha ha' _ φ hp
    have hq := same_density room he hc ha' n _ hb ha.1.controlled ha.2 j φ hp
    rwa [h] at hq)
  rw [Frame.result,Frame.result,propagated_eq,propagated_eq,F.free_formula,F.unit_data,F.unit_data]
  exact congrArg Complex.re hh
end
end ConformalPhi4.Volume

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) swapEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp FluctuationLaw

lemma add_shell {f g h : Sm → ℂ} (A : D.Dynamics P ε) {φ : Sm}
    (hf : Integrable (shellEval A φ f) (lawAt A a))
    (hg : Integrable (shellEval A φ g) (lawAt A a))
    (heq : ∀ ψ, h ψ = f ψ + g ψ) :
    integrate P.L (scalingDimension ε) (lawAt A a) h φ =
      integrate P.L (scalingDimension ε) (lawAt A a) f φ +
      integrate P.L (scalingDimension ε) (lawAt A a) g φ := by
  simp only [integrate,heq]
  exact integral_add hf hg

lemma add_source {a : ℕ} [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (j : E3 → ℝ) (φ : Sm) (u v s t : Activities a)
    (h : density₁ a A g m n 0 v φ =
      density₂ a A g m n 0 u v φ + density₁ a A g m n 0 s φ + density₁ a A g m n 0 t φ) :
    density₁ a A g m n j v φ =
      density₂ a A g m n j u v φ + (density₁ a A g m n j s φ + density₁ a A g m n j t φ) := by
  have hz : smearSource (0:E3 → ℝ) φ = 0 := by simp [smearSource]
  simp only [density₁,density₂,hz,Complex.ofReal_zero,Complex.exp_zero,one_mul] at h
  simp only [density₁,density₂,← mul_add,← add_assoc,h]

include room he hc in
lemma swap_density (ha : 29 ≤ a) (n : ℕ) (hB : IsPoly P.L 0 B) (hC : IsPoly P.L 0 C)
    (hu : Controlled (2*P.κ) (unitSeed A g m n B (a*P.L)))
    (hy : Carries (unitSeed A g m n B (a*P.L)) B)
    (hv : Controlled (2*P.κ) (w (a*P.L))) (hx : Carries (w (a*P.L)) C)
    (ht : Controlled (2*P.κ) (joinSeed A g m n B w (a*P.L)))
    (hs : Carries (joinSeed A g m n B w (a*P.L)) B)
    (j : E3 → ℝ) (φ : Sm) (hp : φ ∈ periodicSet a) :
    let u := unitSeed A g m n B
    let v := seqOne A g m n 0 w
    density₁ a A g m (n+1) j (v a) φ =
      density₂ a A g m (n+1) j (seqOne A g m n 0 u a) (v a) φ +
        (density₁ a A g m (n+1) j (seqMerge A g m n 0 u w a) φ +
        density₁ a A g m (n+1) j (seqOne A g m n 0 (joinSeed A g m n B w) a) φ) := by
  obtain ⟨x,hX⟩ := hB.1.1
  obtain ⟨y,hY⟩ := hC.1.1
  have hj := located_zero B
  have h₁ := density₁_step ha hc n room.triple he hp hv hj.1
    (hx.source P.odd (located_zero _)) (hx y hY)
  have h₂ := density₂_step ha hc n room.triple he hp hu hv hj.1
    (hy.source P.odd hj) (hy x hX) (hx y hY)
  have h₃ := density₁_step ha hc n room.triple he hp ht hj.1 (hs.source P.odd hj) (hs x hX)
  have hi := int₂ ha hc n room.triple he hp hu hv hj.1 (hy.source P.odd hj) (hy x hX) (hx y hY)
  have hi' := int₁ ha hc n room.triple he hp ht hj.1 (hs.source P.odd hj) (hs x hX)
  have hh := add_shell A hi hi' (density_collect A g m n B 0 w)
  rw [h₁,h₂,h₃,← mul_add,next_zero] at hh
  have hv₀ : vacuum a A g m n ≠ 0 := Slice.total_ne _
  have h₄ := mul_left_cancel₀ (mul_ne_zero (show gain a A 0 ≠ 0 from Complex.exp_ne_zero _) hv₀) hh
  exact add_source A g m (n+1) j φ _ _ _ _ h₄

include room he hc in
theorem BeforeShift.one (n : ℕ) (hw : BeforeShift A C w k) :
    BeforeShift A (nextRegion P.L C) (seqOne A g m n 0 w)
      (relabelRemainder P.L 0 1 (oneMark A g m n 0 k)) := by
  have hh := hw.fits.one room he hc n (located_zero _)
  obtain ⟨b,hb⟩ := hw.fits.next_bound
  obtain ⟨x,hx⟩ := hw.poly.1.1
  refine ⟨hh.poly,hh.read,fun X hn _ => relabelRemainder_supported _ X (fun h => hn h.2) _,
    ⟨markBound P (markScale A 0) b 0,?_⟩,hh.localEq⟩
  filter_upwards [hb,eventually_ge_atTop 29] with a h ha _
  have hj := located_zero C
  exact ⟨torusOne_bound room ha he hc n hj.1 (h.2.source P.odd hj) h.1 (h.2 x hx),
    h.2.one _ _ _ _ _⟩
end
end ConformalPhi4.Volume

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) lawsEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp
include room rt he hc in
theorem evaluate_swap (n l : ℕ) (hb : IsPoly P.L 0 B)
    (hw : BeforeShift A C w k) (hj : Located (nextRegion P.L B) j) :
    let U := Limit.unitMark A g m n B
    let T := Limit.contact A g m n B k
    let L := fun x => relabelRemainder P.L 0 1 (oneMark A g m n 0 x)
    let M := relabelRemainder P.L 0 1 (merge A g m n 0 U k)
    let R := fun x => Limit.terminal A g m (n+1+l) (propagate A g m (n+1) j x l)
    let B' := nextRegion P.L B
    series A g m (n+1) l j (L U) (L k) + (R M + R (L T)) =
      series A g m (n+1) l j (Limit.unitMark A g m (n+1) B') (L k) +
        R (Limit.contact A g m (n+1) B' (L k)) := by
  have hu := unit_before room.toRoom hc n hb
  have ht := join_before room.toRoom hc n hb hw
  have hv := hw.one room he hc n
  have hV := hu.fits.one room he hc n (located_zero _)
  have hB := next_poly (P := P) P.odd hb
  have h₁ := eval_pair room rt he hc (n+1) l hV hv.fits hj
  have h₂ := eval_one room rt he hc (n+1) l
    (hu.fits.merged room he hc n (located_zero _) hw.fits) hj
  have h₃ := eval_one room rt he hc (n+1) l (ht.fits.one room he hc n (located_zero _)) hj
  have h₄ := eval_pair room rt he hc (n+1) l (unit_before room.toRoom hc (n+1) hB).fits hv.fits hj
  have h₅ := eval_one room rt he hc (n+1) l (join_before room.toRoom hc (n+1) hB hv).fits hj
  refine Evaluates.eq rt hc (h₁.add (h₂.add h₃)) (h₄.add h₅) ?_
  obtain ⟨_,ha⟩ := hu.fits.next_bound
  obtain ⟨_,hc'⟩ := hw.fits.next_bound
  obtain ⟨_,hd⟩ := ht.fits.next_bound
  filter_upwards [ha,hc',hd,eventually_ge_atTop 29] with a hu₀ hw₀ ht₀ ha₀ _ φ hp
  exact (swap_density room he hc ha₀ n hb hw.poly hu₀.1.controlled hu₀.2 hw₀.1.controlled
    hw₀.2 ht₀.1.controlled ht₀.2 j φ hp).symm.trans
      (density_collect A g m (n+1) (nextRegion P.L B) j (seqOne A g m n 0 w) φ)

include room rt he hc in
theorem swaps_all {C B : ℝ} (F : Frame A g m C B) (n l : ℕ) (hj : Located {Δ₀} j)
    (hy : y.lev = 0) (E : Operators A g m C B n y) (v : EndPoint.RealAt A y) :
    F.Swap E l j v := by
  obtain ⟨w,hw⟩ := anchored_before room he hc hy v.val
  have hb := Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)
  have hj' : Located (nextRegion P.L {Δ₀}) j := by rw [center_next]; exact hj
  have h := evaluate_swap room rt he hc n l hb hw hj'
  dsimp only at h
  rw [center_next] at h
  have hh := congrArg Complex.re h
  simp only [Complex.add_re] at hh
  simp only [Frame.Swap,Frame.singleValue,Frame.pairValue,pair_eq_series,price_eq,F.free_formula,
    Frame.other_formula,F.unit_data]
  exact hh

include room rt he in
theorem comparison_units {C B : ℝ} (F : Frame A g m C B) : F.UnitLaws := by
  refine ⟨fun n l j hj => preserves_all room rt he F.critical F n l hj,
    fun n l j hj y hy => collects_all room rt he F.critical n l hj hy,
    fun n l j hj y hy => swaps_all room rt he F.critical F n l hj hy,
    fun n l j hj y hy ht => touching room rt he F.critical n l hj hy ht⟩

end
end ConformalPhi4.Volume

open MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}

theorem unit_laws_eventually (h₁ : Boosted P 27) (h₂ : Boosted P 81) (D : DCutoff) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m C B : ℝ)
      (F : Frame A g m C B), F.UnitLaws := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  filter_upwards [markRoom_eventually h₁ h₂ D,terminal_eventually h₁ D,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with ε hr ht he
  intro A g m C B F
  have hs : P.A*ε ≤ P.cL := by rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  exact comparison_units (hr A) (ht A) hs F

end ConformalPhi4.Volume
