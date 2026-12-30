import ConformalPhi4.WardDefectComparison
import ConformalPhi4.WardProbeLaw

/-! Measurability in the translation parameter and independence of the enclosing box, with one shell left. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) probeSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp
open FluctuationLaw

open Dynamics.Initial
variable {R M : ℝ} {r : ℕ} {f : Test} (hf : HasCompactSupport f)
  (h : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))

lemma moving_offset (A : D.Dynamics P ε) (n : ℕ) (v : E3) :
    Measurable fun x => (Initial.offset A n (recenter f hf x) : E3 → ℝ) v := by
  have he (x : R3) : (Initial.offset A n (recenter f hf x) : E3 → ℝ) v =
      (Initial.offset A n f : E3 → ℝ) (v + x.ofLp) := by
    rw [H_shift D (dim_lower A) P.L1.le n _ v,H_shift D (dim_lower A) P.L1.le n f,
      ← integral_add_right_eq_self
        (fun y => D.P (scalingDimension ε) 1 ((P.L:ℝ)^n) (euclid (v+x.ofLp) - y) * f y) x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_add euclid,show euclid x.ofLp = x from rfl,add_sub_add_right_eq_sub]; rfl
  simp only [he]
  exact ((sm_cont _).comp (continuous_const.add euclid.symm.continuous)).measurable

lemma moving_wrap (A : D.Dynamics P ε) (n : ℕ) (a : ℕ) [NeZero a]
    (hs : ∀ x, CompactPath (Initial.offset A n (recenter f hf x))) :
    Measurable (fun x => wrap a (hs x)) := by
  apply meas_iff.mpr
  intro v
  let J (s : Finset DCutoff.Grid) (x : R3) :=
    ∑ z ∈ s, (Initial.offset A n (recenter f hf x):E3 → ℝ) (v+DCutoff.move a z)
  refine measurable_of_tendsto_metrizable' (f := J) atTop
    (fun s => Finset.measurable_sum _ fun _ _ => moving_offset hf A n _) (tendsto_pi_nhds.mpr ?_)
  intro x
  obtain ⟨s,hs'⟩ := finite_images (show (0:ℝ) < a by exact_mod_cast NeZero.pos a) (hs x) v
  have hi : Summable (fun z : DCutoff.Grid =>
      (Initial.offset A n (recenter f hf x) : E3 → ℝ) (v + DCutoff.move a z)) :=
    summable_of_ne_finset_zero (s := s) fun z hz => hs' z hz v (Metric.mem_ball_self one_pos)
  exact hi.hasSum

lemma moving_smear :
    Measurable (fun q : R3 × Sm => smearSource (recenter f hf q.1 ∘ euclid) q.2) := by
  have h₁ : Measurable fun q : (R3 × Sm) × E3 => f (euclid q.2 + q.1.1) :=
    f.continuous.measurable.comp ((euclid.continuous.measurable.comp measurable_snd).add
      (measurable_fst.comp measurable_fst))
  have h₂ : Measurable (fun q : (R3 × Sm) × E3 => (q.1.2 : E3 → ℝ) q.2) :=
    joint_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (h₁.mul h₂).stronglyMeasurable.integral_prod_right'.measurable

lemma moving_after (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (hs : ∀ x, CompactPath (Initial.offset A n (recenter f hf x))) (q : ℕ)
    (F : ∀ a : ℕ, [NeZero a] → Sm → ℂ) (hF : ∀ a : ℕ, ∀ [NeZero a], Measurable (F a)) :
    Measurable (fun x => after A g m n 1 (hs x) (recenter f hf x ∘ euclid) F q) := by
  let a := sideAt P.L q 1
  let V (t : R3 × Sm) := blend P.L 1 (scalingDimension ε) (0,t.2)
  have hV : Measurable V :=
    (blend_measurable _ _ _).comp (measurable_const.prodMk measurable_snd)
  have h₁ := ((moving_smear hf).comp (measurable_fst.prodMk hV)).complex_ofReal.cexp
  have h₂ := (hF a).comp (hV.add ((moving_wrap hf A n a hs).comp measurable_fst))
  have := (shells_spec A q 0).1
  exact ((h₁.mul h₂).stronglyMeasurable.integral_prod_right' (ν := shells A q 0)).measurable.div
    measurable_const

end
end ConformalPhi4.Volume

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) densitySiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

open FSp
open FluctuationLaw

open Dynamics.Initial
variable {R M : ℝ} {r : ℕ} {f : Test} (hf : HasCompactSupport f)
  (h : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))

lemma site_measurable (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (i : Site a) :
    Measurable fun φ => siteWeight a A g m n φ i := by
  have hm : Measurable fun u : Sm × R3 => DCutoff.eval u.1 u.2 :=
    joint_meas.comp (measurable_fst.prodMk (euclid.symm.continuous.measurable.comp measurable_snd))
  have h (b c d : ℝ) : Measurable fun u : Sm × R3 => density b c d u.1 u.2 := by
    unfold density wick4 wick2
    fun_prop
  exact ((h _ _ _).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (cell a ∩ tile i))).measurable.neg.exp.complex_ofReal

lemma plain_measurable (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (a : ℕ) [NeZero a] :
    Measurable (density₀ a A g m n) := by
  unfold density₀ Z gasOn
  exact Finset.measurable_sum _ fun _ _ =>
    (Finset.measurable_prod _ fun _ _ => site_measurable _ _ _ _ _).mul
      (Finset.measurable_prod _ fun _ _ => local_meas (torusK_local A g m n _))

lemma inserted_measurable (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (v : A.RealV) (a : ℕ) [NeZero a] :
    Measurable (density₁ a A g m n 0 (initialMark a A v.val.val Δ₀)) := by
  have hv := initialMark_local a (rep_input (x := Δ₀) rfl v.val) Δ₀
  rw [show values (A.representative v.val) = v.val.val from rep_eq _] at hv
  unfold density₁ Marked insertOne gOut
  refine ((smearSource_measurable (located_zero ∅).1).complex_ofReal.cexp).mul
    (Finset.measurable_sum _ fun Y _ => (local_meas (hv Y)).mul ?_)
  exact Finset.measurable_sum _ fun _ _ =>
    (Finset.measurable_prod _ fun _ _ => site_measurable _ _ _ _ _).mul
      (Finset.measurable_prod _ fun _ _ => local_meas (torusK_local A g m n _))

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
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
  {R M : ℝ} (h : Initial.BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
  {x : R3} (hf : HasCompactSupport f) (hb : Encloses (Initial.boxAt x r) f)
open MobileSource

variable [NeZero P.L]

def readApprox (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Test)
    (h : CompactPath (Initial.offset A n f)) (w : Integrands) (q : ℕ) :=
  (after A g m n 1 h (f ∘ euclid) w q).re

def relative (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Test)
    (h : CompactPath (Initial.offset A n f)) (w : Integrands) :=
  limUnder atTop (readApprox A g m n f h w)

def numerator (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (v : A.RealV) : Integrands :=
  fun a _ => density₁ a A g m n 0 (initialMark a A v.val.val Δ₀)

def denominator (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) : Integrands :=
  fun a _ => density₀ a A g m n

include hb in
lemma offset_confined (A : D.Dynamics P ε) (n : ℕ) :
    Confined (Initial.boxAt x r) (Initial.offset A n f) :=
  fun _ ht => hb _ (Initial.H_support D (Initial.dim_lower A) P.L1.le n f ht)

include room rt he hc hf hb in
theorem approximate_limits (n : ℕ) (v : A.RealV) (hs : CompactPath (Initial.offset A n f)) :
    let z := Real.exp (quadratic (f ∘ euclid) (band A 1) / 2)
    let u := readApprox A g m n f hs
    Tendsto (u (numerator A g m n v)) atTop (𝓝 (z *
      (Volume.combined A g m n 1 (Initial.boxAt x r) (Initial.offset A n f)
        (f ∘ euclid) v.val.val).re)) ∧
    Tendsto (u (denominator A g m n)) atTop (𝓝 (z * den A g m n 1 r x f)) := by
  intro z u
  have hX := Initial.boxAt_poly P.odd.pos x r
  have hH := offset_confined hb A n
  have hJ := Initial.Encloses.located (B := Initial.boxAt x r) (f := f) hb hf
  have hv := bare_before room he hc (rep_input (x := Δ₀) rfl v.val) (mem_singleton_self _) 0
  have he' : values (A.representative v.val) = v.val.val := rep_eq _
  rw [he'] at hv
  have h₁ := (Complex.continuous_re.tendsto _).comp (after_pair room rt he hc n 1 hX hH hJ hv)
  have h₂ := (Complex.continuous_re.tendsto _).comp (after_single room rt he hc n 1 hX hH hJ)
  have hz : Complex.exp ((quadratic (f ∘ euclid) (band A 1):ℂ)/2) = (z:ℂ) := by
    simp [z,Complex.ofReal_exp]
  rw [hz,Complex.re_ofReal_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

include room rt he hc hf hb in
theorem relative_formula (n : ℕ) (v : A.RealV) (hs : CompactPath (Initial.offset A n f)) :
    reading A g m n 1 r x f v =
      relative A g m n f hs (numerator A g m n v) /
      relative A g m n f hs (denominator A g m n) - Frame.finalValue A g m n 1 0 v.val.val := by
  obtain ⟨h₁,h₂⟩ := approximate_limits room rt he hc hf hb n v hs
  rw [reading_formula room rt he hc hf hb,relative,relative,h₁.limUnder_eq,h₂.limUnder_eq,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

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
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
  {R M : ℝ} (h : Initial.BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
  {x : R3} (hf : HasCompactSupport f) (hb : Encloses (Initial.boxAt x r) f)
open MobileSource

include room rt he hc in
theorem probe_law : ProbeLaw A g m := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  constructor
  · intro R M f r h hr n v
    let j := Initial.recenter f h.compact
    have hp (x) := (Initial.recenter_test h x).bounded.compact
    have hb (x) : Encloses (Initial.boxAt (-x) r) (j x) := (Initial.recenter_test h x).encloses hr
    have hs (x) : CompactPath (Initial.offset A n (j x)) := (offset_confined (hb x) A n).compact
    have hm (w : Integrands) (hw : ∀ a, ∀ [NeZero a], Measurable (w a))
        (hlim : ∀ x, ∃ z, Tendsto (readApprox A g m n (j x) (hs x) w) atTop (𝓝 z)) :
        Measurable (fun x => relative A g m n (j x) (hs x) w) := by
      refine measurable_of_tendsto_metrizable
        (f := fun q x => readApprox A g m n (j x) (hs x) w q)
        (fun q => Complex.continuous_re.measurable.comp (moving_after h.compact A g m n hs q w hw)) (tendsto_pi_nhds.mpr ?_)
      intro x
      obtain ⟨z,hz⟩ := hlim x
      rw [relative,hz.limUnder_eq]; exact hz
    have hl (x) := approximate_limits room rt he hc (hp x) (hb x) n v (hs x)
    have hu := hm (numerator A g m n v) (fun a _ => inserted_measurable A g m n v a)
      (fun x => ⟨_,(hl x).1⟩)
    have hv := hm (denominator A g m n) (fun a _ => plain_measurable A g m n a)
      (fun x => ⟨_,(hl x).2⟩)
    rw [show (fun x => reading A g m n 1 r (-x) (j x) v) = _ from
      funext fun x => relative_formula room rt he hc (hp x) (hb x) n v (hs x)]
    exact (hu.div hv).sub_const _
  intro R M f r l h hr hl n v x
  have hx := Initial.recenter_test h x
  have hb : Encloses (Initial.boxAt (-x) r) _ := hx.encloses hr
  have hb' : Encloses (Initial.boxAt (-x) l) _ := hx.encloses hl
  have hs := (offset_confined hb A n).compact
  exact (relative_formula room rt he hc hx.bounded.compact hb n v hs).trans
    (relative_formula room rt he hc hx.bounded.compact hb' n v hs).symm

end
end ConformalPhi4.Limit
