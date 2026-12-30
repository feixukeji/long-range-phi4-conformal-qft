import ConformalPhi4.WardUnitComparison
import ConformalPhi4.Limit.Bounds

/-! Initial displacements, terminal estimates and comparison laws for a common choice of critical couplings. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins
open Dynamics
local instance (priority := high) prefEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {B C : Finset Blk} {w : Sequence} {k : Data A} {y : Blk} {j : E3 → ℝ}
variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)

lemma drop_shift {H : Sm} (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (h : Confined B H)
    (j : E3 → ℝ) {u : Activities a} (hu : Carries u B) (hw : Local (w a)) (φ : Sm) :
    density₂ a A g m n j u (shifted h.compact w a) φ =
      density₂ a A g m n j u (w a) φ := by
  rw [density₂,density₂,Pair,Pair,insertTwo,insertTwo]
  refine congrArg (_ * ·) (sum_congr rfl fun Y _ => ?_)
  by_cases hs : Disjoint (project a B) Y
  · exact congrArg (· * _) (hw.off h hs φ)
  obtain ⟨r,hr,hy⟩ := not_disjoint_iff.mp hs
  obtain ⟨b,hb,he⟩ := project_witness hr
  have hy' : residue a b ∈ Y := show reduce a b.pos ∈ Y from he.symm ▸ hy
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun X hx => ?_
  have hb' : residue a b ∉ X := fun hX =>
    (mem_filter.mp hx).2 _ hy' _ hX (adj_refl _)
  simp only [atField,hu b hb X hb',Pi.zero_apply,zero_mul,mul_zero]

include room rt he hc in
lemma drop_shift_series {H : Sm} (n l : ℕ) (hb : IsPoly P.L 0 B) (h : Confined B H)
    (hj : Located B j) (hw : BeforeShift A C w k) :
    series A g m n l j (Limit.move A H (Limit.unitMark A g m n B)) (Limit.move A H k) =
      series A g m n l j (Limit.move A H (Limit.unitMark A g m n B)) k := by
  have hu := (unit_before room.toRoom hc n hb).shift h hb.2
  have hv := hw.shift h hb.2
  refine Evaluates.eq rt hc (eval_pair room rt he hc n l hu hv hj)
    (eval_pair room rt he hc n l hu hw.fits hj) ?_
  obtain ⟨_,hb'⟩ := hu.bound
  obtain ⟨_,hw'⟩ := hw.bound
  filter_upwards [hb',hw'] with a hu' hw₀ _ φ _
  exact drop_shift A g m n h j hu'.2 hw₀.1.1 φ

include room rt he hc in
theorem prefix_laws : Frame.PrefixLaws A g m := by
  constructor
  · intro n l r f hf hr y hy v
    obtain ⟨w,hw⟩ := anchored_before room he hc hy v
    have h : Confined (EndPoint.blocks r) (Initial.offset A n f) :=
      fun _ hx => hr _ (Initial.H_support D (Initial.dim_lower A) P.L1.le n f hx)
    rw [pair_eq_series,pair_eq_series]
    exact drop_shift_series room rt he hc n l (Initial.blocks_poly P.odd.pos r) h (hr.located hf) hw
  · intro n l B j hj u hu y hy
    obtain ⟨x,hx⟩ := hu.1.1.1
    have hw := bare_before room he hc hu hx 0
    have h := congrArg Complex.re (evaluate_collect room rt he hc n l hw (Wick.single_poly P.L hy) hj)
    rw [Complex.add_re] at h
    rw [pair_eq_series,price_eq,price_eq]
    exact h
  · intro n l B j hj u hu x hx y hy ht v
    have hw := fits_initial hu hx
    obtain ⟨w',hw'⟩ := anchored_before room he hc hy v
    rw [pair_eq_series]
    refine Evaluates.eq rt hc (eval_pair room rt he hc n l hw hw'.fits hj)
      (evaluate_zero _ _ _ _ _ _) ?_
    obtain ⟨_,h₁⟩ := hw.bound
    obtain ⟨_,h₂⟩ := hw'.bound
    filter_upwards [h₁,h₂] with a h₁ h₂ _ φ _
    have h₃ : At (residue a x) (atField (initialMark a A (values u) x) φ) := by
      intro X hX; rw [atField,h₁.2 x hx X hX]; rfl
    have h₄ : At (residue a y) (atField (w' a) φ) := by
      intro X hX; rw [atField,h₂.2 _ (mem_singleton_self _) X hX]; rfl
    have h₅ : Adj (residue a x) (residue a y) := adj_reduce
      ((tch_same P.odd.pos 0 x.pos y.pos).mp (by
        rwa [show (⟨0,x.pos⟩:Blk) = x from Blk.ext (hu.1.2 x hx).symm rfl,
          show (⟨0,y.pos⟩:Blk) = y from Blk.ext hy.symm rfl]))
    rw [readPair,density₂,pair_zero _ _ h₃ h₄ h₅,mul_zero]

end
end ConformalPhi4.Volume
open MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
theorem prefix_laws_eventually (h₁ : Boosted P 27) (h₂ : Boosted P 81) (D : DCutoff) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → Frame.PrefixLaws A g m := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  filter_upwards [markRoom_eventually h₁ h₂ D,terminal_eventually h₁ D,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with ε hr ht he
  intro A g m hc
  have hs : P.A*ε ≤ P.cL := by rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  exact prefix_laws (hr A) (ht A) hs hc
end ConformalPhi4.Volume

open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
open scoped SchwartzMap
open Volume

theorem EndPoint.of_limit {J : ℝ} (H : A.Critical g m) (hg : 0 < g)
    (hs : Limit.SingleFormula D P ε) (ht : ∀ i, Limit.Terminal A g m J i) :
    EndPoint.Input A g m := by
  refine ⟨fun i => (ht i).bound,fun n a ν hν => ?_⟩
  have hb : Limit.Encloses {Δ₀} 0 := by
    intro x hx
    obtain ⟨y,hy,_⟩ := hx
    simp at hy
  have hh : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) 0 0 := by
    intro x
    simp
  have hf : HasCompactSupport (0 : 𝓢(R3,ℝ)) := by simp [HasCompactSupport]
  have h := hs A g m hg H n (EndPoint.depth a) 0 hf {Δ₀} (Wick.single_poly _ rfl) hb 0 hh ν hν
  cases a <;> exact h

theorem EndPoint.limits_of_terminal {J : ℝ} (ht : ∀ i, Limit.Terminal A g m J i) :
    EndPoint.Limits A g m := fun i X hx => (ht i).limit X hx

theorem Frame.normalized_of_limit (H : A.Critical g m) (hg : 0 < g)
    (hs : Limit.SingleFormula D P ε) (cuts : EndPoint.Cuts A g m) :
    Frame.Normalized A g m := by
  intro n i
  choose ν hν using fun q => (cuts n i q).exists
  have hb : Limit.Encloses {Δ₀} 0 := by simp [Limit.Encloses]
  have hh : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) 0 0 := by intro x; simp
  have hf : HasCompactSupport (0 : 𝓢(R3,ℝ)) := by simp [HasCompactSupport]
  have ht := hs A g m hg H n i 0 hf {Δ₀} (Wick.single_poly _ rfl) hb 0 hh ν hν
  have ht₁ : Limit.transform A g m n i {Δ₀} 0 0 = 1 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun q => ?_)
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hν q
    simp
  have he : Limit.move A 0 (Limit.unitMark A g m n {Δ₀}) = Limit.unitMark A g m n {Δ₀} := by
    funext X φ; simp [Limit.move]
  have hprop (i : ℕ) :
      Volume.propagate A g m n 0 (Limit.unitMark A g m n {Δ₀}) i =
      Initial.propagate A g m n 0 (EndPoint.unitMark A g m n {Δ₀}) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Volume.propagate,Initial.propagate,ih]; rfl
  simp only [Limit.transform, Limit.variance,show ∀ x, (0:Limit.Test) x = 0 from fun _ => rfl,
    mul_zero,integral_zero,zero_div,Real.exp_zero,one_mul,Limit.run,he,
    show (0:Limit.Test) ∘ euclid = (0:E3 → ℝ) from rfl,hprop] at ht₁
  exact ht₁

theorem Initial.run_limit (n r i : ℕ) (f : Initial.Test) :
    Initial.run A g m n r f i = Limit.run A g m n (Limit.blocks r) f (Initial.offset A n f) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold Initial.run Limit.run at ih ⊢
    rw [Initial.propagate,Volume.propagate,ih]
    rfl

theorem Initial.first_limit (n r : ℕ) (f : Initial.Test) (v : A.V y) :
    Initial.firstJoin A g m n r f v = Limit.move A (Initial.offset A n f)
      (Limit.contact A g m n (Limit.blocks r) v.val) := rfl

theorem Frame.floor_of_limit (H : A.Critical g m) (hg : 0 < g)
    (hs : Limit.SingleFormula D P ε) : Frame.Floor A g m := by
  intro R M r f hf hr n l
  have h := Limit.terminal_floor hs H hg n l (f := f) (R := R) (M := M) hf hr
  let t := Limit.varianceCost D M (Limit.testMass R M) / 2
  have he : Initial.offset A n f = Limit.offset A n f := by
    apply Subtype.ext
    funext x
    exact (Initial.H_shift D (Initial.dim_lower A) P.L1.le n f x).trans
      (Limit.H_shift D (Limit.dim_lower A) P.L1.le n f x).symm
  rw [Frame.SourcePath.den,Initial.run_limit,he]
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos t).le)

theorem Frame.comparison_of_limit (F : Frame A g m C B) (hg : 0 < g)
    (hs : Limit.SingleFormula D P ε) (cuts : EndPoint.Cuts A g m)
    {J : ℝ} (ht : ∀ i, Limit.Terminal A g m J i)
    (hu : F.UnitLaws) (hp : Frame.PrefixLaws A g m) : Frame.Comparison A g m C B F :=
  ⟨EndPoint.of_limit F.critical hg hs ht,Frame.normalized_of_limit F.critical hg hs cuts,
    EndPoint.limits_of_terminal ht,hu,hp,Frame.floor_of_limit F.critical hg hs⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics

open Filter Topology
namespace ConformalPhi4.Flow.FC.DCutoff
open BMS Volume Dynamics
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}

theorem compared_of_boosted (D : DCutoff) (h₁ : Boosted P 27) (h₂ : Boosted P 81) :
    D.Compared P := by
  have h := limit_input h₁ h₂ D
  obtain ⟨_,_,ht⟩ := h.terminal
  filter_upwards [h.single,ht,unit_laws_eventually h₁ h₂ D,prefix_laws_eventually h₁ h₂ D]
    with ε hs hT hu hp
  intro A g m C B F hg cuts
  exact Frame.comparison_of_limit F hg hs cuts (hT A g m F.critical) (hu A g m C B F)
    (hp A g m F.critical)

theorem contactPlans_of_BMS (H : BMSEstimates) (D : DCutoff) (N : NoiseBasis ρ) :
    ∃ K > 0, ∃ K₂ > 0, D.ContactPlans N K K₂ := by
  obtain ⟨K,hK,K₂,h₂,_,_,κ,κ',c,A,G,Gh,h⟩ := shared_plans 10 H N
  refine ⟨K,hK,K₂,h₂,κ,κ',c,A,G,Gh,?_⟩
  filter_upwards [h] with L hL ho
  obtain ⟨P,hP,ha,hb,hc,hd,he,hf,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := hL ho
  exact ⟨P,hP,ha,hb,hc,hd,he,hf,h₀,h₁,h₂,h₃,h₄,h₅,h₆,compared_of_boosted D h₇ h₈⟩

theorem contactFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ ContactFamily D P K K₂ J := by
  obtain ⟨ρ,N,h⟩ := uniform hD
  obtain ⟨K,hK,K₂,h₂,hp⟩ := contactPlans_of_BMS H D N
  exact ⟨ρ,N,K,hK,K₂,h₂,contacts_of_plans h hK h₂ hp⟩

theorem pointFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧ PointFamily D P K K₂ J := by
  obtain ⟨ρ,N,h⟩ := uniform hD
  obtain ⟨K,hK,K₂,h₂,hp⟩ := contactPlans_of_BMS H D N
  exact ⟨ρ,N,K,hK,K₂,h₂,points_of_plans h hK h₂ hp⟩

end ConformalPhi4.Flow.FC.DCutoff
