import ConformalPhi4.WardBlockChart

/-! The finite torus corresponding to each intermediate insertion.
Only the marked activity travels through the initial source-free shells.
The two quotients have the same unmarked background. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open MobileSource
open Initial (gridPoint recenter recenter_test)
variable (d : WardCase F U ν) (hf : HasCompactSupport f)
variable [NeZero P.L]

open FluctuationLaw Extraction Ins

local instance (priority := high) lineSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

def periodicLine (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.RealV) (t : ℝ) :
    Volume.Cylinder := fun a _ φ =>
  Volume.Z (siteWeight a A g m k φ) (atField (torusK A g m k a) φ +
    (t:ℂ) • atField (initialMark a A v.val.val Δ₀) φ)

lemma periodicLine_eq (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.RealV) (t : ℝ)
    (a : ℕ) [NeZero a] (φ : Sm) :
    periodicLine A g m k v t a φ = density₀ a A g m k φ +
      (t:ℂ) * density₁ a A g m k 0 (initialMark a A v.val.val Δ₀) φ := by
  let w := initialMark a A v.val.val Δ₀
  have h : Volume.At (residue a Δ₀) ((t:ℂ) • atField w φ) := by
    intro Y hY
    unfold w; rw [Pi.smul_apply,atField,initialMark_at a A v.val.val Δ₀ Y hY]; simp
  have hz : smearSource 0 = 0 := by ext; simp [smearSource]
  rw [periodicLine,Volume.Z,Volume.gas_add adj_refl (fun _ _ => adj_symm) _ _ _ h,density₁,
    hz,Pi.zero_apply,Complex.ofReal_zero,Complex.exp_zero,one_mul]
  simp only [w,density₀,Volume.Z,Marked,insertOne,mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

structure RootChange (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) [NeZero P.L] where
  mark : A.RealV
  seed : Volume.Sequence
  matching : BeforeShift A {Δ₀} seed mark.val.val
  line : ℝ → Volume.Cylinder
  affine : ∀ (t : ℝ) (a : ℕ) [NeZero a] (φ : Sm),
    line t a φ = density₀ a A g m k φ + (t:ℂ) * density₁ a A g m k 0 (seed a) φ

def rawChange (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.RealV) :
    RootChange A g m k where
  mark := v
  seed a _ := initialMark a A v.val.val Δ₀
  line := periodicLine A g m k v
  affine := periodicLine_eq A g m k v
  matching := by
    have hv := rep_input (x := Δ₀) rfl v.val
    have he : values (A.representative v.val) = v.val.val := rep_eq _
    rw [← he]
    refine ⟨hv.1,readable_regular hv.2.1.2.2,fun X hx _ => hv.2.1.1 X (fun hh => hx hh.2) _,
      ⟨(large A 0 0 P.κ (values (A.representative v.val))).toReal,?_⟩,agrees_anchor (y := Δ₀) rfl ?_⟩
    · exact Eventually.of_forall fun a _ =>
        ⟨initialMark_norm a hv (mem_singleton_self _),Carries.initial hv Δ₀⟩
    filter_upwards [eventually_ge_atTop 3] with a ha _ using initialMark_eq ha hv (mem_singleton_self _)

def physicalChange (F : Dynamics.Frame A g m C B) (room : Room A) (k : ℕ) (x : A.Tangent)
    (hx : ‖x‖ ≤ 1/10) (w : Volume.Sequence) (hw : DerivativeLift A g m k x w) :
    RootChange A g m k where
  mark := F.markMap k x
  seed := torusDerivative A g m k Δ₀ x w
  line t := tangentGas A g m k Δ₀ x w t
  affine t _ _ φ := tangentGas_eq A g m k Δ₀ x w _ φ
  matching := by
    have he : (F.markMap k x).val.val = blockData A g m k Δ₀ x :=
      (F.critical.blockMark_eq F.small F.units rfl k x).1
    rw [he]
    exact torusDerivative_before (F := F) (y := Δ₀) rfl hx room hw

def periodicFree (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : RootChange A g m k) : ℕ → Volume.Sequence
  | 0 => v.seed
  | i+1 => seqOne A g m (k+i) 0 (periodicFree A g m k v i)

include d in
lemma WardCase.periodic_shift (k i : ℕ) (v : RootChange A g m k) :
    BeforeShift A {Δ₀} (periodicFree A g m k v i) (forwardFree F k i v.mark).val.val := by
  obtain ⟨room,_,he,_⟩ := d.ready
  induction i with
  | zero => exact v.matching
  | succ i ih =>
    have h := ih.one room he F.critical (k+i)
    rw [Volume.center_next] at h
    rw [forwardFree,LinearMap.comp_apply,F.free_formula,periodicFree]
    exact h

def vacuumTerm (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (w : Volume.Sequence) (q : ℕ) : ℝ :=
  let a := sideAt P.L q l
  (Volume.run A q l (density₁ a A g m n 0 (w a)) / Volume.run A q l (density₀ a A g m n)).re

def sourcedTerm (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (f : Test)
    (h : CompactPath (Initial.offset A n f)) (w : Volume.Sequence) (q : ℕ) : ℝ :=
  (after A g m n l h (f ∘ euclid) (readOne A g m n 0 w) q).re /
    (after A g m n l h (f ∘ euclid) (fun a _ => density₀ a A g m n) q).re

include d in
lemma WardCase.vacuum_limit (k i l : ℕ) (v : RootChange A g m k) :
    Tendsto (vacuumTerm A g m (k+i) l (periodicFree A g m k v i)) atTop
      (𝓝 (Frame.finalValue A g m (k+i) l 0 (forwardFree F k i v.mark).val.val)) := by
  obtain ⟨room,rt,he,_⟩ := d.ready
  have h := run_single_limit room rt he F.critical (k+i) l (d.periodic_shift k i v).fits
    (Volume.located_zero _)
  simp only [quadratic,Pi.zero_apply,zero_mul,integral_zero,Complex.ofReal_zero,zero_div,
    Complex.exp_zero,one_mul] at h
  rw [price_eq]
  exact (Complex.continuous_re.tendsto _).comp h

include d hf in
lemma WardCase.sourced_limit {x : R3} (hr : Encloses (Initial.boxAt x r) f)
    (k i l : ℕ) (v : RootChange A g m k) (h : CompactPath (Initial.offset A (k+i) f))
    (hd : den A g m (k+i) l r x f ≠ 0) :
    Tendsto (sourcedTerm A g m (k+i) l f h (periodicFree A g m k v i)) atTop
      (𝓝 ((Volume.combined A g m (k+i) l (Initial.boxAt x r)
         (Initial.offset A (k+i) f) (f ∘ euclid) (forwardFree F k i v.mark).val.val).re /
           den A g m (k+i) l r x f)) := by
  obtain ⟨room,rt,he,_⟩ := d.ready
  have hX := Initial.boxAt_poly P.odd.pos x r
  have hH := offset_confined hr A (k+i)
  have hJ := Initial.Encloses.located (B := Initial.boxAt x r) (f := f) hr hf
  have h₁ := (Complex.continuous_re.tendsto _).comp
    (after_pair room rt he F.critical (k+i) l hX hH hJ (d.periodic_shift k i v))
  have h₂ := (Complex.continuous_re.tendsto _).comp
    (after_single room rt he F.critical (k+i) l hX hH hJ)
  let z := Real.exp (quadratic (f ∘ euclid) (band A l) / 2)
  have hz : Complex.exp ((quadratic (f ∘ euclid) (band A l):ℂ)/2) = (z:ℂ) := by
    simp [z,Complex.ofReal_exp]
  rw [hz,Complex.re_ofReal_mul] at h₁ h₂
  have hp : 0 < z := Real.exp_pos _
  have heq : (terminal A g m (k+i+l) (Volume.propagate A g m (k+i) (f ∘ euclid)
      (unitData A g m (k+i) (Initial.boxAt x r) (Initial.offset A (k+i) f)) l)).re =
      den A g m (k+i) l r x f := by rw [den,price_eq]; rfl
  rw [heq] at h₂
  have ht := h₁.div h₂ (mul_ne_zero hp.ne' hd)
  rw [mul_div_mul_left _ _ hp.ne'] at ht
  exact ht

def periodicRoot (A : D.Dynamics P ε) (g m : ℝ) (hf : HasCompactSupport f)
    (k i l : ℕ) (v : RootChange A g m k) (z : Volume.Grid) (q : ℕ) :=
  let x := displacement P i z
  let b := chooseBox f hf
  let h : Encloses (Initial.boxAt (-x) b.r) (recenter f hf x) :=
    (recenter_test b.bounded x).encloses b.radius
  let w := periodicFree A g m k v i
  sourcedTerm A g m (k+i) l (recenter f hf x) (offset_confined h A (k+i)).compact w q -
    vacuumTerm A g m (k+i) l w q

theorem WardCase.periodic_limit (k i l : ℕ) (v : RootChange A g m k) (z : Volume.Grid) :
    Tendsto (periodicRoot A g m hf k i l v z) atTop (𝓝 (d.rootForm hf k i l z v.mark)) := by
  let x := displacement P i z
  let b := chooseBox f hf
  let u := recenter f hf x
  have h : Encloses (Initial.boxAt (-x) b.r) u := (recenter_test b.bounded x).encloses b.radius
  have hd : den A g m (k+i) l b.r (-x) u ≠ 0 := by
    have hv := d.floor b.bounded b.radius (k+i) l x
    change 1 ≤ _ * |den A g m (k+i) l b.r (-x) u| at hv
    intro he; rw [he,abs_zero,mul_zero] at hv; linarith
  have hr := recenter_compact hf x
  have hs := d.sourced_limit hr h k i l v (offset_confined h A (k+i)).compact hd
  have ht := hs.sub (d.vacuum_limit k i l v)
  rw [← reading_formula d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical hr h] at ht
  exact ht

def periodicWindow (F : Dynamics.Frame A g m C B) (hf : HasCompactSupport f)
    (k i l r q : ℕ) :=
  ∑ z ∈ box 0 r, periodicRoot A g m hf k i l (rawChange A g m k (F.markMap k (F.velocity k))) z q

lemma WardCase.window_limit (k i l r : ℕ) :
    Tendsto (periodicWindow F hf k i l r) atTop
      (𝓝 (∑ z ∈ box 0 r, d.rootForm hf k i l z (F.markMap k (F.velocity k)))) :=
  tendsto_finsetSum _ fun z _ => d.periodic_limit hf k i l (rawChange A g m k (F.markMap k (F.velocity k))) z

theorem WardCase.iterated_limit (k i l : ℕ) :
    Tendsto (fun r => limUnder atTop (periodicWindow F hf k i l r)) atTop
      (𝓝 (d.bulkAt hf k i l)) := by
  have h := (d.root_summable hf k i l (F.markMap k (F.velocity k))).hasSum.comp grid_exhaustion
  exact h.congr fun r => (d.window_limit hf k i l r).limUnder_eq.symm

end
end ConformalPhi4.Limit
