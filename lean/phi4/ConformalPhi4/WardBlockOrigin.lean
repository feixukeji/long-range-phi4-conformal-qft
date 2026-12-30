import ConformalPhi4.WardBlockSpatial

/-! Recenter the bare block, keeping the box radius fixed. At depth zero
the reading coincides term by term with the canonical block derivative. -/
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
open Initial (gridPoint recenter recenter_apply)

def originMark (F : Dynamics.Frame A g m C B) : A.RealV :=
  F.markMap 0 (initialTangent F.critical F.small)

lemma originMark_eq (F : Dynamics.Frame A g m C B) :
    (originMark F).val.val = startMark F Δ₀ :=
  (F.critical.blockMark_eq F.small F.units rfl 0 _).1

variable (d : WardCase F U ν) (hf : HasCompactSupport f)
local notation "δ" => scalingDimension ε

include d hf in
theorem WardCase.mobile_cell {x : R3} (hr : Encloses (Initial.boxAt x r) f) (n l : ℕ) :
    reading A g m n l r x f (F.pointFlow (originMark F) n) =
      ∫ t in cb Δ₀, defect D (actual D δ g m P.L n l (d.data.gaussian n l) f) t := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let γ := d.data.gaussian n l
  let c := D.P δ 0 1 0
  have law := d.data.law n l
  have hp (q) : IsProbabilityMeasure (γ q) := (law q).1
  obtain ⟨room,rt,he,hs,hi,h₆⟩ := d.ready
  have h := h₆ n l γ law f hf
  have h₀ := h₆ n l γ law 0 HasCompactSupport.zero
  let v := originMark F
  let k := A.representative v.val
  have hk : Volume.Input A P.κ {Δ₀} k := rep_input rfl v.val
  have hkv : values k = v.val.val := rep_eq v.val
  have hoff (X) (hx : ¬ X ⊆ collar Δ₀) (φ) : values k X φ = 0 := by
    rw [hkv,originMark_eq,startMark_support F rfl hx]
  have heval (φ : Sm) : observable A g m (collar Δ₀) (values k) φ =
      (cellDefect D δ g m c Δ₀ φ:ℂ) := by
    rw [hkv,originMark_eq,startMark_eval F rfl,bare_variance]
  have ht := cell_sample P P.odd.pos (dim_lower A) d.positive law hf h c (y := Δ₀) rfl
  have hv := cell_sample P P.odd.pos (dim_lower A) d.positive law HasCompactSupport.zero h₀ c
    (y := Δ₀) rfl
  have he₀ : Encloses (blocks r) 0 := by simp [Encloses]
  have h₁ := box_inserted_limit hs hi F.critical d.positive law hf
    (Initial.boxAt_poly P.odd.pos x r) hr hk hoff heval ht.1
  have h₂ := inserted_limit hs hi F.critical d.positive law HasCompactSupport.zero he₀ hk hoff heval hv.1
  have h₃ := tendsto_nhds_unique h₁ ht.2
  have h₄ := tendsto_nhds_unique h₂ hv.2
  rw [bare_vacuum room rt he F.critical hk,hkv] at h₄
  rw [hkv] at h₃
  rw [mobile_quotient room rt he F.critical hf hr _ (F.pointFlow_eq _ _) l,
    F.pointFlow_eq,h₃,h₄]
  exact cell_difference P h h₀ (weightAt_meas D δ g m P.odd.pos n l hf)
    (weightAt_meas D δ g m P.odd.pos n l HasCompactSupport.zero) D δ g m c
    (lowerScale_pos P.odd.pos n l) (lowerScale_le P.odd.pos n l)
    ((d.data.ward f hf).tail n l) rfl

lemma recenter_compact (hf : HasCompactSupport f) (x : R3) :
    HasCompactSupport (recenter f hf x) := hf.comp_homeomorph (Homeomorph.addRight x)

include d hf in
lemma WardCase.defect_translate (n l : ℕ) (x : R3) (z : E3) :
    let a := actual D δ g m P.L n l (d.data.gaussian n l)
    defect D (a (recenter f hf x)) z = defect D (a f) (z+(P.L:ℝ)^n • x.ofLp) := by
  intro a
  let c := D.P δ 0 1 0
  let γ := d.data.gaussian n l
  have law := d.data.law n l
  have hp (q) : IsProbabilityMeasure (γ q) := (law q).1
  let W := weightAt D δ g m P.L n l
  have h6 := d.ready.2.2.2.2.2 n l γ law
  have hc (p : Test) (h : HasCompactSupport p) (t : E3) :
      localDefect D δ g m c γ (W p) t - localDefect D δ g m c γ (W 0) t =
        defect D (a p) t :=
    centered_difference (h6 p h) (h6 _ HasCompactSupport.zero)
      (weightAt_meas D δ g m P.odd.pos n l h)
      (weightAt_meas D δ g m P.odd.pos n l HasCompactSupport.zero) _ _ _ _ _ _
  have he (p : Test) (h : HasCompactSupport p) :
      localDefect D δ g m c γ (W (recenter p h x)) z =
        localDefect D δ g m c γ (W p) (z+(P.L:ℝ)^n • x.ofLp) := by
    let Λ := (P.L:ℝ)^n
    let t := Λ⁻¹ • euclid z
    have hz : Λ • t.ofLp = z := smul_inv_smul₀ (pow_ne_zero n (zero_lt_one.trans P.L1).ne') z
    have hz' : Λ • (t+x).ofLp = z+Λ • x.ofLp := (smul_add Λ t.ofLp x.ofLp).trans
      (congrArg (· + Λ • x.ofLp) hz)
    have h' := recenter_compact h x
    have hu := recentered_defect P.odd.pos (dim_lower A) d.positive law h' t (h6 _ h') c
    have hv := recentered_defect P.odd.pos (dim_lower A) d.positive law h (t+x) (h6 _ h) c
    have hab : recenter (recenter p h x) h' t = recenter p h (t+x) := by
      ext; simp only [recenter_apply,add_assoc]
    rw [hab,hz] at hu
    rw [hz'] at hv
    exact tendsto_nhds_unique hu hv
  have hzero := he (0:Test) HasCompactSupport.zero
  rw [show recenter 0 HasCompactSupport.zero x = 0 from by ext; rfl] at hzero
  rw [← hc _ (recenter_compact hf x),← hc _ hf,he _ hf,hzero]

def bareGrid (F : Dynamics.Frame A g m C B) (f : Test) (hf : HasCompactSupport f)
    (n l : ℕ) (z : Volume.Grid) :=
  let x := ((P.L:ℝ)^n)⁻¹ • gridPoint z
  reading A g m n l (chooseBox f hf).r (-x) (recenter f hf x) (F.pointFlow (originMark F) n)

include d hf in
lemma WardCase.grid_origin (n l : ℕ) (z : Volume.Grid) :
    bareGrid F f hf n l z = ∫ t in cb (Blk.mk 0 z),
      defect D (actual D δ g m P.L n l (d.data.gaussian n l) f) t := by
  let b := chooseBox f hf
  let x := ((P.L:ℝ)^n)⁻¹ • gridPoint z
  let t : E3 := fun i => (z i:ℝ)
  have h : (P.L:ℝ)^n • x.ofLp = t :=
    smul_inv_smul₀ (pow_ne_zero n (zero_lt_one.trans P.L1).ne') t
  have hu := Initial.recenter_test b.bounded x
  have hv : Encloses (Initial.boxAt (-x) b.r) (recenter f hf x) := hu.encloses b.radius
  rw [bareGrid,d.mobile_cell (recenter_compact hf x) hv,
    ← integral_indicator (cb_meas _),← integral_indicator (cb_meas _)]
  conv_rhs => rw [← integral_add_right_eq_self _ t]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he : y+t ∈ cb ⟨0,z⟩ ↔ y ∈ cb Δ₀ := by
    simp only [cb,Set.mem_ofPred_eq,Pi.add_apply,t,Δ₀,Pi.zero_apply,Int.cast_zero]
    exact forall_congr' fun i => and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)
  simp only [Set.indicator,he,d.defect_translate hf n l x,h]

include d hf in
theorem WardCase.origin_sum (n l : ℕ) :
    HasSum (bareGrid F f hf n l) (∫ x, spatialField A g m d.data.gaussian f n l x) := by
  let b := chooseBox f hf
  have hr : Encloses (blocks b.r) f := encloses_blocks b.radius b.bounded.1
  exact (d.bare_sum hf hr n l).congr_fun (fun z =>
    (d.grid_origin hf n l z).trans (d.cell_read hf hr (y := ⟨0,z⟩) rfl n l).symm)

include d hf in
theorem WardCase.block_zero (l : ℕ) :
    F.canonicalJ 0 l f = ∫ x, spatialField A g m d.data.gaussian f 0 l x := by
  refine (d.ctx.bulk_sum d.floor d.lin 0 l f hf).unique
    ((d.origin_sum hf 0 l).congr_fun fun z => ?_)
  rw [blockResponse_eq d.lin _ _ hf,bareGrid,pow_zero,inv_one,one_smul]
  rfl

end
end ConformalPhi4.Limit
