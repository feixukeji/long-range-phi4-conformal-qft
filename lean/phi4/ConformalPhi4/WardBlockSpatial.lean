import ConformalPhi4.WardBlockSample

/-! For every pair of depths the point integral is the sum of the
responses of the unprojected initial block marks. -/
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

open Ward1 (NN)
variable {s : ℝ} {u : ResponseFields}

lemma defect_integrable_parts (D : DCutoff) (hs : 0 < s) (ht : s ≤ 1)
    (hr : RegularFields u) (hi : Tails u s) :
    Integrable u.N ∧ Integrable (fun p : E3 × E3 => D.u (euclid (p.1-p.2)) * u.Q p)
      (volume.prod volume) := by
  constructor
  · simpa only [coeff_dil,one_mul] using coeff_pair_int 1 0 hr.act.1 hi.act
  have h := endLeft_int D 0 hs ht hr hi 1 0
  unfold endLeft at h
  simpa only [Real.one_rpow,one_smul,one_mul,coeff_dil,Measure.volume_eq_prod] using h

lemma defect_integrable (D : DCutoff) (hs : 0 < s) (ht : s ≤ 1)
    (hr : RegularFields u) (hi : Tails u s) : Integrable (defect D u) := by
  obtain ⟨h₁,h₂⟩ := defect_integrable_parts D hs ht hr hi
  exact h₁.add (h₂.integral_prod_left.const_mul _)

lemma defect_cell (D : DCutoff) (hs : 0 < s) (ht : s ≤ 1)
    (hr : RegularFields u) (hi : Tails u s) (y : Blk) :
    (∫ x in cb y, defect D u x) =
      (∫ x in cb y, u.N x) + ∫ p, pairWeight D y p * u.Q p := by
  obtain ⟨h₁,h₂⟩ := defect_integrable_parts D hs ht hr hi
  let H := fun p : E3 × E3 => D.u (euclid (p.1-p.2)) * u.Q p
  have he : (fun p => pairWeight D y p * u.Q p) =
      fun p => (1/2:ℝ) * (Prod.fst ⁻¹' cb y).indicator H p := by
    funext p
    by_cases h : p ∈ Prod.fst ⁻¹' cb y
    · rw [pairWeight,Set.indicator_of_mem h,Set.indicator_of_mem h,halfShell,D.shell_eq]
      unfold H; ring
    rw [pairWeight,Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul,mul_zero]
  rw [he,integral_const_mul,Measure.volume_eq_prod,integral_prod _
    (h₂.indicator (measurable_fst (cb_meas y)))]
  unfold defect
  rw [integral_add h₁.integrableOn (h₂.integral_prod_left.const_mul _).integrableOn,
    integral_const_mul]
  refine congrArg (fun a : ℝ => (∫ x in cb y, u.N x) + 1 / 2 * a) ?_
  rw [← integral_indicator (cb_meas y)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ cb y
  · simp only [Set.indicator,Set.mem_preimage,hx,if_true]
  simp [Set.indicator,hx]

lemma cell_difference (P : Plan N) {γ : ℕ → Measure Sm} [∀ q, IsProbabilityMeasure (γ q)]
    {W W₀ : ℕ → Sm → ℝ} (h : DegreeSix γ W) (h₀ : DegreeSix γ W₀)
    (hw : ∀ q, Measurable (W q)) (hw₀ : ∀ q, Measurable (W₀ q))
    (D : DCutoff) (Δ g m c : ℝ) (hs : 0 < s) (ht : s ≤ 1)
    (hi : Tails (fields γ W W₀ Δ g m c) s) (hy : y.lev = 0) :
    cellLimit D Δ g m c y γ W - cellLimit D Δ g m c y γ W₀ =
      ∫ x in cb y, defect D (fields γ W W₀ Δ g m c) x := by
  have hr := fields_regular h h₀ hw hw₀ Δ g m c
  have hn {w} (hp : DegreeSix γ w) (hm : ∀ q, Measurable (w q)) :
      IntegrableOn (onePoint γ w (NN Δ g m c)) (cb y) := by
    have hb := onePoint_field hm (Ward1.NN_cont ..) (hp.transport Δ g m c)
    simpa using! hb.integrable (integrable_const (μ := volume.restrict (cb y)) (1:ℝ))
  have hp := pairWeight_integrable P D hy
  have h₁ := (twoPoint_field hw h g m c).integrable hp
  have h₂ := (twoPoint_field hw₀ h₀ g m c).integrable hp
  simp only [Function.uncurry] at h₁ h₂
  rw [defect_cell D hs ht hr hi,cellLimit,cellLimit,add_sub_add_comm,
    ← integral_sub (hn h hw) (hn h₀ hw₀),← integral_sub h₁ h₂]
  simp only [fields,Pi.sub_apply,mul_sub]

lemma grid_cells (H : E3 → ℝ) (hi : Integrable H) :
    HasSum (fun z : Volume.Grid => ∫ x in cb (Blk.mk 0 z), H x) (∫ x, H x) := by
  let S := fun z => cb (Blk.mk 0 z)
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro x y h
    exact Set.disjoint_left.mpr fun z hz hz' => h (congrArg Blk.pos
      (((home_iff (y := Blk.mk 0 x) rfl z).mp hz).trans
        ((home_iff (y := Blk.mk 0 y) rfl z).mp hz').symm))
  have he : (⋃ z, S z) = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨(homeCell x).pos,(home_iff rfl x).mpr rfl⟩
  have h := hasSum_integral_iUnion (fun z => cb_meas (Blk.mk 0 z)) hd hi.integrableOn
  rw [he,setIntegral_univ] at h
  exact h

variable (d : WardCase F U ν) (hf : HasCompactSupport f) (hr : Encloses (blocks r) f)
local notation "δ" => scalingDimension ε

include d hf hr in
theorem WardCase.cell_read (hy : y.lev = 0) (n l : ℕ) :
    insertionValue A g m n l r f (startMark F y) =
      ∫ x in cb y, defect D (actual D δ g m P.L n l (d.data.gaussian n l) f) x := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let γ := d.data.gaussian n l
  let c := D.P δ 0 1 0
  have law := d.data.law n l
  have hp (q) : IsProbabilityMeasure (γ q) := (law q).1
  obtain ⟨room,rt,he,hs,hi,h₆⟩ := d.ready
  have h := h₆ n l γ law f hf
  have h₀ := h₆ n l γ law 0 HasCompactSupport.zero
  let v := F.critical.blockMark F.small F.units hy 0 (initialTangent F.critical F.small)
  let k := A.representative v.val
  have hk : Volume.Input A P.κ {y} k := rep_input hy v.val
  have hkv : values k = startMark F y := (rep_eq v.val).trans
    (F.critical.blockMark_eq F.small F.units hy 0 _).1
  have hoff (X) (hx : ¬ X ⊆ collar y) (φ) : values k X φ = 0 := by
    rw [hkv,startMark_support F hy hx]
  have heval (φ : Sm) : observable A g m (collar y) (values k) φ =
      (cellDefect D δ g m c y φ:ℂ) := by
    rw [hkv,startMark_eval F hy,bare_variance]
  have ht := cell_sample P P.odd.pos (dim_lower A) d.positive law hf h c hy
  have hv := cell_sample P P.odd.pos (dim_lower A) d.positive law HasCompactSupport.zero h₀ c hy
  have he₀ : Encloses (blocks r) 0 := by simp [Encloses]
  have h₁ := inserted_limit hs hi F.critical d.positive law hf hr hk hoff heval ht.1
  have h₂ := inserted_limit hs hi F.critical d.positive law HasCompactSupport.zero he₀ hk hoff heval hv.1
  have h₃ := tendsto_nhds_unique h₁ ht.2
  have h₄ := tendsto_nhds_unique h₂ hv.2
  rw [bare_vacuum room rt he F.critical hk,hkv] at h₄
  rw [hkv] at h₃
  rw [bare_quotient,h₃,h₄]
  exact cell_difference P h h₀ (weightAt_meas D δ g m P.odd.pos n l hf)
    (weightAt_meas D δ g m P.odd.pos n l HasCompactSupport.zero) D δ g m c
    (lowerScale_pos P.odd.pos n l) (lowerScale_le P.odd.pos n l)
    ((d.data.ward f hf).tail n l) hy

include d hf hr in
theorem WardCase.bare_sum (n l : ℕ) :
    HasSum (fun z : Volume.Grid => insertionValue A g m n l r f (startMark F ⟨0,z⟩))
      (∫ x, spatialField A g m d.data.gaussian f n l x) := by
  have h := d.data.ward f hf
  let a := actual D δ g m P.L n l (d.data.gaussian n l) f
  have hi : Integrable (defect D a) := defect_integrable D (lowerScale_pos P.odd.pos n l)
    (lowerScale_le P.odd.pos n l) (h.regular n l) (h.tail n l)
  have he : (∫ x, defect D a x) = ∫ x, spatialField A g m d.data.gaussian f n l x := by
    simpa only [one_mul] using! defect_scale (pow_pos (zero_lt_one.trans P.L1) n)
      (fun _ => 1) (defect D a)
  rw [← he]
  refine HasSum.congr_fun (grid_cells _ hi) ?_
  exact fun z => (d.cell_read hf hr (y := ⟨0,z⟩) rfl n l)

end
end ConformalPhi4.Limit
