import ConformalPhi4.WardBlockBalance

/-! A local representative for the derivative. Values on nonperiodic
fields are defined by measurable limits of the real difference quotients. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) eqLocalSite (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
section
variable (A : D.Dynamics P ε) (p : A.S.rg.Point) [NeZero P.L] {X : Finset (Site a)}
  {α : Type*} [MeasurableSpace α] {u : α → Sm}

omit [NeZero P.L] in
lemma Sees.stateFactor (hu : Sees u X) {i : Site a} (hi : i ∈ X) (W : Finset (Site a)) :
    Measurable fun t => (stateSlice a A p (u t)).factor W i := by
  let l := block 1 (rep i)
  let Y := lifted 1 (rep i) W
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  have hr : Reads l u := by
    intro y hy
    refine hu (euclid y) ⟨rep i,by rwa [reduce_rep],fun j => ?_⟩
    simp only [Nat.cast_one,one_mul]
    exact mem_cube.mp (cb_sub_cube (cubeInterior_subset_cb l hy)) j
  have H := A.trace_bound (X := {l}) (i := 1) (by simp [l,block])
  have ht : Regular (stepF₁ P.L ε A.J.D.cov A.J.M.P (A.S.rg.input p) Y l) :=
    H.extract_regular A.J.D P.odd _ Y _
  exact (measurable_const.add (hr.apply ht)).cexp

lemma Sees.stateV (hu : Sees u X) {i : Site (a*P.L)} (hi : parent a P.L i ∈ X) :
    Measurable fun t => (stateSlice a A p (u t)).v i := by
  have he : Sees (fun t => down P.L ε (u t)) {i} := by
    intro x hx
    have hy : ({i} : Finset _).image (parent a P.L) ⊆ X := by simpa
    exact measurable_const.mul (hu _ (rescale_region P.odd.pos (region_parent P.odd hy hx)))
  exact he.bare _ _ _ (mem_singleton_self _)

lemma Sees.stateP (hu : Sees u X) {i : Site (a*P.L)} (hi : parent a P.L i ∈ X) :
    Measurable fun t : α × Sm => (stateSlice a A p (u t.1)).p i t.2 := by
  have hy : ({i} : Finset _).image (parent a P.L) ⊆ X := by simpa
  exact ((hu.down_add P.odd ε hy).bare _ _ _ (mem_singleton_self _)).sub
    ((hu.stateV A p hi).comp measurable_fst)

variable {γ : Measure Sm} [IsFiniteMeasure γ]
theorem state_meas {u : α → Sm} (hu : Sees u X) {k : α → Activities (a*P.L)}
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Measurable fun t : α × Sm => k t.1 Y t.2) :
    Measurable fun t => (stateSlice a A p (u t)).output γ (k t) X := by
  let b := fun t => stateSlice a A p (u t)
  have hv (i) (hi : i ∈ X) : Measurable fun t => (b t).grouped i :=
    Finset.measurable_prod _ fun x hx => hu.stateV A p ((mem_filter.mp hx).2.symm ▸ hi)
  have ha : Measurable fun t => ∏ i ∈ X, (b t).vac i := by
    simp only [b,Slice.vac,stateSlice,Slice.initial]
    exact measurable_const
  refine ha.inv.mul (extract_meas (T := Adj) univ (small a) X (F := fun t => (b t).factor)
    (K := fun t => (b t).integrated γ (k t)) hv ?_ (fun _ hi W => hu.stateFactor A p hi W))
  exact fun _ hy => integrated_meas (s := b) (fun _ hi => hu.stateV A p hi)
    (fun _ hi => hu.stateP A p hi) hk hy


end
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (k : ℕ)

include ha room hc hx in
lemma update_local {t : ℝ} (ht : ‖t‖ ≤ 2) :
    Local (updateAt A g m k x t a) := by
  have hK := (disk_full hc hx (z := (t:ℂ)) (by simpa using ht)
    (ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)) room.toRoom k).1
  rw [diskPatch_real] at hK
  apply local_of_parametric
  intro β _ u Y hu
  have := (lawAt_spec A a).1
  exact state_meas A (layerPath A g m k x t) hu (γ := lawAt A a)
    (k := fun i => inNoise (L := P.L) ε (u i)
      (patchedK A g m k (layerPath A g m k x t) (a*P.L)))
    (fun W hw => hK.eval (hu.down_add P.odd ε hw))

def localSlope (v : ℝ → ℂ) (n : ℕ) := slope v 0 (1/((n:ℝ)+1))

def extendDeriv (v : ℝ → ℂ) :=
  (limsup (fun n => (localSlope v n).re) atTop : ℝ) +
    (limsup (fun n => (localSlope v n).im) atTop : ℝ) * Complex.I

lemma extendDeriv_eq {v : ℝ → ℂ} (h : DifferentiableAt ℝ v 0) :
    extendDeriv v = deriv v 0 := by
  have ha : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show 0 < 1/((n:ℝ)+1) by positivity).ne'⟩
  have ht : Tendsto (localSlope v) atTop (𝓝 (deriv v 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).comp ha
  exact (congrArg₂ (fun x y : ℝ => (x:ℂ)+y*Complex.I)
    (Complex.continuous_re.continuousAt.tendsto.comp ht).limsup_eq
    (Complex.continuous_im.continuousAt.tendsto.comp ht).limsup_eq).trans (Complex.re_add_im _)

def localVelocity (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) : Sequence :=
  fun a _ Y ψ => extendDeriv (fun t => updateAt A g m k x t a Y ψ)

include hc hx ha hφ room in
lemma localVelocity_eq (Y : Finset (Site a)) :
    localVelocity A g m k x a Y φ = updatedVelocity A g m k x a Y φ :=
  extendDeriv_eq (update_diff hc hx ha hφ room.toRoom k Y)

include hc hx ha room in
lemma localVelocity_local :
    Local (localVelocity A g m k x a) := by
  apply local_of_parametric
  intro β _ u Y hu
  let G (i : β) (t) := updateAt A g m k x t a Y (u i)
  have hm (t : ℝ) (ht : ‖t‖ ≤ 2) : Measurable fun i => G i t :=
    (update_local hc hx ha room k ht).eval hu
  have hs (n : ℕ) : Measurable fun i => localSlope (G i) n := by
    have h : ‖1/((n:ℝ)+1)‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
    simp only [localSlope,slope_def_module]
    exact ((hm _ h).sub (hm 0 (by simp))).const_smul _
  have h₁ := Measurable.limsup (fun n => Complex.continuous_re.measurable.comp (hs n))
  have h₂ := Measurable.limsup (fun n => Complex.continuous_im.measurable.comp (hs n))
  exact (Complex.continuous_ofReal.measurable.comp h₁).add
    ((Complex.continuous_ofReal.measurable.comp h₂).mul_const _)

include hc hx ha in
lemma localVelocity_supported :
    Supported (localVelocity A g m k x a) := by
  intro Y hY
  funext ψ
  have h (n : ℕ) : localSlope (fun t => updateAt A g m k x t a Y ψ) n = 0 := by
    have h' (t : ℝ) (ht : ‖t‖ ≤ 2) : updateAt A g m k x t a Y ψ = 0 := by
      have hv := disk_adm hc hx (z := t) (by simpa using ht) k
      rw [disk_real] at hv
      exact congrFun (patch_supported (A := A) hv ha g m k hc Y hY) ψ
    have h : ‖1/((n:ℝ)+1)‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
    rw [localSlope,slope_def_module,h' _ h,h' _ (by simp)]
    simp
  simp [localVelocity,extendDeriv,h]

end
end ConformalPhi4.Volume
