import ConformalPhi4.WardSlopeComparison
import ConformalPhi4.WardSpectralFamily

/-! Keep the transported unit up to the final ratio. The source and vacuum readings then cancel its scalar contribution. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) projectedEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp
open FluctuationLaw

def SameVac (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (w : Sequence) :=
  ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a,
    density₁ a A g m n 0 (w a) φ = density₀ a A g m n φ

include room he hc in
lemma SameVac.step {n : ℕ} (h : SameVac A g m n w) (hw : BeforeShift A B w k) :
    SameVac A g m (n+1) (seqOne A g m n 0 w) := by
  obtain ⟨_,ht⟩ := hw.fits.next_bound
  obtain ⟨x,hx⟩ := hw.poly.1.1
  have hh : Tendsto (fun a : ℕ => a*P.L) atTop atTop :=
    tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_right _ P.odd.pos) tendsto_id
  filter_upwards [ht,hh.eventually h,eventually_ge_atTop 29] with a hu hd ha _ φ hp
  have hj := located_zero B
  have h₁ := density₁_step ha hc n room.triple he hp hu.1.controlled hj.1
    (hu.2.source P.odd hj) (hu.2 x hx)
  have h₂ : integrate P.L (scalingDimension ε) (lawAt A a)
      (density₁ (a*P.L) A g m n 0 (w (a*P.L))) φ =
      integrate P.L (scalingDimension ε) (lawAt A a) (density₀ (a*P.L) A g m n) φ := by
    refine integral_congr_ae ?_
    filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hz
    rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hz
    apply hd
    rw [blend,pow_one]
    exact down_add_periodic hp hz ε
  rw [h₂,density₀_step ha hc n room.triple he hp,gain_zero,one_mul,next_zero] at h₁
  exact (mul_left_cancel₀ (show vacuum a A g m n ≠ 0 from Slice.total_ne _) h₁).symm

include room he hc in
theorem free_unit_sequence (n i : ℕ) :
    ∃ w : Sequence, BeforeShift A {Δ₀} w
      (propagate A g m n 0 (Limit.unitMark A g m n {Δ₀}) i) ∧ SameVac A g m (n+i) w := by
  induction i with
  | zero =>
    refine ⟨unitSeed A g m n {Δ₀},unit_before room.toRoom hc n (Wick.single_poly P.L rfl),
      Eventually.of_forall fun a _ φ _ => ?_⟩
    exact congrFun (density_unit0 A g m n {Δ₀}) φ
  | succ i ih =>
    obtain ⟨w,hw,hv⟩ := ih
    have h := hw.one room he hc (n+i)
    rw [center_next] at h
    rw [propagate,sourceAt_zero]
    exact ⟨_,h,hv.step room he hc hw⟩

end
end ConformalPhi4.Volume
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) insertedEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp
open FluctuationLaw

variable {H : Sm} {n l : ℕ} {z : ℂ} {f : Integrands}

lemma Evaluates.scale (h : Evaluates A g m n l j f z) (c : ℂ) :
    Evaluates A g m n l j (fun a _ φ => c * f a φ) (c * z) := by
  obtain ⟨p,hp,h⟩ := h
  refine ⟨fun q => c * p q,hp.const_mul c,?_⟩
  filter_upwards [h] with q hq
  rw [mul_left_comm]; exact hq.mul c

def wrappedOne (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (h : CompactPath H)
    (j : E3 → ℝ) (w : Sequence) : Integrands :=
  fun a _ => dressed h j a (density₁ a A g m n 0 (w a))

include room rt he hc in
theorem eval_dressed (n l : ℕ) (hb : IsPoly P.L 0 B) (h : Confined B H)
    (hj : Located B j) (hw : BeforeShift A C w k) :
    Evaluates A g m n l j (wrappedOne A g m n h.compact j w)
      (combined A g m n l B H j k) := by
  have hu := (unit_before room.toRoom hc n hb).shift h hb.2
  have hv := hw.shift h hb.2
  have ht := (join_before room.toRoom hc n hb hw).shift h hb.2
  obtain ⟨p,hp,hq⟩ := (eval_pair room rt he hc n l hu hv hj).add
    (eval_one room rt he hc n l ht hj)
  refine ⟨p,hp,?_⟩
  filter_upwards [hq] with q hq'
  exact hq'.congr fun φ _ => (split_pair A g m n h φ j w).symm

include room rt he hc in
theorem combined_vacuum (n i l : ℕ) (hb : IsPoly P.L 0 B) (h : Confined B H) (hj : Located B j) :
    combined A g m (n+i) l B H j (propagate A g m n 0 (Limit.unitMark A g m n {Δ₀}) i) =
      Limit.terminal A g m (n+i+l) (propagate A g m (n+i) j (unitData A g m (n+i) B H) l) := by
  obtain ⟨w,hw,hd⟩ := free_unit_sequence room he hc n i
  have hu := (unit_before room.toRoom hc (n+i) hb).shift h hb.2
  refine Evaluates.eq rt hc (eval_dressed room rt he hc (n+i) l hb h hj hw)
    (eval_one room rt he hc (n+i) l hu hj) ?_
  filter_upwards [hd] with a ha _ φ hp
  have hp' : φ + wrap a h.compact ∈ periodicSet a :=
    fun x z => congrArg₂ (· + ·) (hp x z) (wrap_periodic h.compact x z)
  exact (congrArg (_ * ·) (ha _ hp')).trans (split_single A g m (n+i) h φ j)

end
end ConformalPhi4.Volume
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) linearEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp
open FluctuationLaw

variable {H : Sm} {u v : A.RealV}

lemma initial_linear (a : ℕ) [NeZero a] (A : D.Dynamics P ε)
    (u v : Data A) (c : ℝ) (X : Finset (Site a)) (φ : Sm) :
    initialMark a A (u+c • v) Δ₀ X φ =
      initialMark a A u Δ₀ X φ + (c:ℂ) * initialMark a A v Δ₀ X φ := by
  unfold initialMark
  split <;> simp [evalData,Complex.real_smul]

lemma wrapped_linear (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (h : CompactPath H) (j : E3 → ℝ) (u v : Data A) (c : ℝ) (φ : Sm) :
    wrappedOne A g m n h j (fun b _ => initialMark b A (u+c • v) Δ₀) a φ =
      wrappedOne A g m n h j (fun b _ => initialMark b A u Δ₀) a φ +
      (c:ℂ) * wrappedOne A g m n h j (fun b _ => initialMark b A v Δ₀) a φ := by
  simp only [wrappedOne,dressed,density₁,Marked,insertOne,atField,initial_linear,add_mul,
    sum_add_distrib,mul_add,mul_assoc,← Finset.mul_sum]
  ring

include room rt he hc in
theorem eval_center (n l : ℕ) (hb : IsPoly P.L 0 B) (h : Confined B H)
    (hj : Located B j) (v : A.RealV) :
    Evaluates A g m n l j (wrappedOne A g m n h.compact j (fun a _ => initialMark a A v.val.val Δ₀))
      (combined A g m n l B H j v.val.val) := by
  have hv := bare_before room he hc (rep_input (x := Δ₀) rfl v.val) (mem_singleton_self _) 0
  have he' : values (A.representative v.val) = v.val.val := rep_eq _
  rw [he'] at hv
  exact eval_dressed room rt he hc n l hb h hj hv

include room rt he hc in
theorem combined_linear (n l : ℕ) (hb : IsPoly P.L 0 B) (h : Confined B H)
    (hj : Located B j) (u v : A.RealV) (c : ℝ) :
    combined A g m n l B H j (u+c • v).val.val =
    combined A g m n l B H j u.val.val + (c:ℂ)*combined A g m n l B H j v.val.val := by
  have ht := eval_center room rt he hc n l hb h hj
  exact Evaluates.eq rt hc (ht (u+c • v)) ((ht u).add ((ht v).scale c))
    (Eventually.of_forall fun a _ φ _ => wrapped_linear a A g m n h.compact j _ _ c φ)

end
end ConformalPhi4.Volume
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
variable {C B : ℝ} {U : PairPlan P} {F : Dynamics.Frame A g m C B}
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    {x : R3} (hf : HasCompactSupport f) (hr : Encloses (Initial.boxAt x r) f)
    (ctx : F.Context U)

include room rt he hc hf hr in
lemma reading_formula (n l : ℕ) (v : A.RealV) :
    MobileSource.reading A g m n l r x f v =
      (Volume.combined A g m n l (Initial.boxAt x r) (Initial.offset A n f)
        (f ∘ euclid) v.val.val).re / MobileSource.den A g m n l r x f -
      Frame.finalValue A g m n l 0 v.val.val := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have hb := Initial.boxAt_poly P.odd.pos x r
  obtain ⟨w,hw⟩ := anchored_before room he hc rfl v.val
  have h : Confined (Initial.boxAt x r) (Initial.offset A n f) :=
    fun _ hx => hr _ (Initial.H_support D (Initial.dim_lower A) P.L1.le n f hx)
  have hr' : Initial.Encloses (Initial.boxAt x r) f := hr
  have h₀ := drop_shift_series room rt he hc n l hb h (hr'.located hf) hw
  simp only [MobileSource.reading,mobilePair,pair_eq_series,price_eq,Volume.combined,
    unitData,Complex.add_re,h₀]
  rfl

include room rt he ctx hf hr in
lemma reading_linear (n l : ℕ) (u v : A.RealV) (c : ℝ) :
    MobileSource.reading A g m n l r x f (u+c • v) =
      MobileSource.reading A g m n l r x f u + c * MobileSource.reading A g m n l r x f v := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have hc := F.critical
  have h : Confined (Initial.boxAt x r) (Initial.offset A n f) :=
    fun _ hx => hr _ (Initial.H_support D (Initial.dim_lower A) P.L1.le n f hx)
  have hr' : Initial.Encloses (Initial.boxAt x r) f := hr
  have hm := Volume.combined_linear room rt he hc n l (Initial.boxAt_poly P.odd.pos x r)
    h (hr'.located hf) u v c
  obtain ⟨R,_,hR,_⟩ := ctx.mobile_forms (y := Δ₀) rfl (located_zero {Δ₀}).1
    (le_rfl : Volume.mass 0 ≤ Volume.mass 0) n l
  have hR' (z : A.RealV) := (hR z).symm
  simp only [reading_formula room rt he hc hf hr,hm,Complex.add_re,
    Complex.re_ofReal_mul,hR',map_add,map_smul,smul_eq_mul]
  ring

include room rt he ctx hf hr in
lemma reading_neutral (n l i a : ℕ) (hn : i+a = n)
    (hd : MobileSource.den A g m n l r x f ≠ 0) :
    MobileSource.reading A g m n l r x f (F.neutral i a) = 0 := by
  subst n
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have hc := F.critical
  have h : Confined (Initial.boxAt x r) (Initial.offset A (i+a) f) :=
    fun _ hx => hr _ (Initial.H_support D (Initial.dim_lower A) P.L1.le (i+a) f hx)
  have hr' : Initial.Encloses (Initial.boxAt x r) f := hr
  have hh := Volume.combined_vacuum room rt he hc i a l (Initial.boxAt_poly P.odd.pos x r)
    h (hr'.located hf)
  have ht : Frame.finalValue A g m (i+a) l 0 (F.neutral i a).val.val = 1 := by
    have ht := Frame.propagate_add A g m i 0 (EndPoint.unitMark A g m i {Δ₀}) a l
    rw [Frame.source_zero] at ht
    rw [F.neutral_eq,Frame.finalValue,ht,Nat.add_assoc]
    exact ctx.links.normalized _ _
  rw [reading_formula room rt he hc hf hr,ht,F.neutral_eq,propagated_eq]
  rw [show EndPoint.unitMark A g m i {Δ₀} = Limit.unitMark A g m i {Δ₀} from rfl,hh]
  rw [MobileSource.den,price_eq] at hd ⊢
  exact sub_eq_zero.mpr (div_self hd)

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
variable {C B : ℝ} {U : PairPlan P} {F : Dynamics.Frame A g m C B}
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    {x : R3} (hf : HasCompactSupport f) (hr : Encloses (Initial.boxAt x r) f)
    (ctx : F.Context U)

include room rt he ctx hf hr in
theorem projected_quotient {odd : Bool} (q : Track F 0 odd) (n l : ℕ)
    (hd : MobileSource.den A g m n l r x f ≠ 0) :
    MobileSource.reading A g m n l r x f (q.v n) =
      (inserted A g m n l (Initial.boxAt x r) f (Initial.offset A n f) (q.v 0).val.val).re /
        transform A g m n l (Initial.boxAt x r) f (Initial.offset A n f) -
        Frame.finalValue A g m n l 0 (Initial.propagate A g m 0 0 (q.v 0).val.val n) := by
  have h := q.project_read n (MobileSource.reading A g m n l r x f)
    (reading_linear room rt he hf hr ctx n l)
    (fun i a hn => reading_neutral room rt he hf hr ctx n l i a hn hd)
  rw [h,mobile_quotient room rt he F.critical hf hr _ (F.pointFlow_eq _ _) l,F.pointFlow_eq]

end
end ConformalPhi4.Limit
