import ConformalPhi4.Volume.Recursion

/-! Measurability of the periodic recursion, including on winding supports.
All external parameters may vary in any measurable space. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Polymer Classical

variable {a L : ℕ} [NeZero a] [NeZero L] {X : Finset (Site a)}
  {α : Type*} [MeasurableSpace α] {u : α → Sm}

local instance (priority := high) outEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

def Local (K : Activities a) := ∀ X, K X ∈ localRing 1 X

def Sees (u : α → Sm) (X : Finset (Site a)) :=
  ∀ x ∈ region 1 X, Measurable fun t => eval (u t) x

omit [NeZero a] in
lemma Local.eval {K : Activities a} (hk : Local K) (hu : Sees u X) :
    Measurable fun t => K X (u t) := by
  obtain ⟨F,hF,he⟩ := hk X
  rw [he]
  exact hF.comp (measurable_pi_lambda _ fun x => hu x.val x.property)

omit [NeZero a] in
lemma local_iff (K : Activities a) :
    Local K ↔ ∀ X, Measurable[MeasurableSpace.comap (observe (region 1 X)) inferInstance] (K X) := by
  refine ⟨fun hk X => ?_,fun h X => (h X).exists_eq_measurable_comp⟩
  obtain ⟨F,hF,he⟩ := hk X
  rw [he]
  exact hF.comp (Measurable.of_comap_le le_rfl)

omit [NeZero a] in
lemma sees_self (X : Finset (Site a)) :
    @Sees a Sm (MeasurableSpace.comap (observe (region 1 X)) inferInstance) id X := by
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe (region 1 X)) inferInstance
  have hm : Measurable (observe (region 1 X)) := Measurable.of_comap_le le_rfl
  exact fun x hx => (measurable_pi_apply (⟨x,hx⟩ : region 1 X)).comp hm

lemma region_parent (ho : Odd L) {Y : Finset (Site (a*L))} (hy : Y.image (parent a L) ⊆ X) :
    region 1 Y ⊆ region L X := by
  rintro x ⟨b,hb,hx⟩
  have he : reduce a (ConformalPhi4.Lattice.par L b) ∈ X := by
    rw [← parent_reduce]; exact hy (mem_image_of_mem _ hb)
  refine ⟨_,he,fun j => ?_⟩
  have h : 2 * |(b j : ℝ) - L * ((ConformalPhi4.Lattice.par L b j : ℤ) : ℝ)| ≤
      (L:ℝ)-1 := by
    exact_mod_cast (show 2 * |b j - (L:ℤ)*ConformalPhi4.Lattice.par L b j| ≤
      (L:ℤ)-1 from Tiling.par_bound ho _)
  have hh := hx j
  simp only [Nat.cast_one,one_mul] at hh
  linarith [abs_sub_le (x j) (b j:ℝ) ((L:ℝ)*(ConformalPhi4.Lattice.par L b j:ℝ))]

omit [NeZero a] [NeZero L] in
lemma rescale_region (hL : 0 < L) {x : R3} (hx : x ∈ region L X) :
    (L:ℝ)⁻¹ • x ∈ region 1 X := by
  obtain ⟨b,hb,he⟩ := hx
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  refine ⟨b,hb,fun i => ?_⟩
  change |(L:ℝ)⁻¹ * x i - (1:ℕ) * (b i:ℝ)| ≤ ((1:ℕ):ℝ)/2
  rw [Nat.cast_one,one_mul,← mul_le_mul_iff_right₀ hp,
    ← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_inv_cancel_left₀ hp.ne']
  exact (he i).trans_eq (by ring)

theorem Local.noise {K : Activities (a*L)} (hk : Local K) (ho : Odd L)
    (e : ℝ) (φ : Sm) (Y : Finset (Site (a*L))) :
    inNoise (L := L) e φ K Y ∈ localRing L (Y.image (parent a L)) := by
  let S := region L (Y.image (parent a L))
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe S) inferInstance
  have hm : Measurable (observe S) := Measurable.of_comap_le le_rfl
  have he : Sees (fun ζ => down L e φ + ζ) Y := by
    intro x hx
    exact measurable_const.add ((measurable_pi_apply
      (⟨x,region_parent ho (Subset.refl _) hx⟩ : S)).comp hm)
  exact (hk.eval he).exists_eq_measurable_comp

lemma Sees.down_add (hu : Sees u X) (ho : Odd L) (e : ℝ) {Y : Finset (Site (a*L))}
    (hy : Y.image (parent a L) ⊆ X) :
    Sees (fun p : α × Sm => down L e (u p.1) + p.2) Y := by
  intro x hx
  have hm := hu _ (rescale_region ho.pos (region_parent ho hy hx))
  exact (measurable_const.mul (hm.comp measurable_fst)).add ((eval_meas x).comp measurable_snd)

omit [NeZero a] in
lemma Sees.bare (hu : Sees u X) (g m c : ℝ) {i : Site a} (hi : i ∈ X) :
    Measurable fun t => Volume.bare g m c (u t) i := by
  have h : Measurable[MeasurableSpace.comap (observe (tile i)) inferInstance]
      (fun ζ => Volume.bare g m c ζ i) := by
    have h' := (action_local g m c 0 i (Set.Subset.refl _)).neg.exp.complex_ofReal
    simp only [zero_add] at h'
    exact h'
  obtain ⟨F,hF,he⟩ := h.exists_eq_measurable_comp
  change Measurable ((fun ζ => Volume.bare g m c ζ i) ∘ u)
  rw [he]
  refine hF.comp (measurable_pi_lambda _ fun x => hu x.val ?_)
  exact ⟨nearest x.val, (show reduce a (nearest x.val) = i from x.property).symm ▸ hi,
    fun j => by simpa using nearest_bound x.val j⟩

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

theorem Reads.apply {σ : ℕ} {hσ : 2 ≤ σ} {l : Blk} (hr : Reads l u)
    {k : BMS.Field σ hσ {l} → ℂ} (hk : Regular k) :
    Measurable fun t => k (restrictSmooth σ hσ {l} (u t)) := by
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  obtain ⟨K,rfl⟩ := hk
  exact K.smooth.continuous.measurable.comp (restrict_meas hσ (f := u) (Y := {l})
    (fun x hx => by rw [mem_singleton.mp hx]; exact hr))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) [NeZero P.L]

omit [NeZero P.L] in
lemma Sees.factor (hu : Sees u X) {i : Site a} (hi : i ∈ X) (W : Finset (Site a)) :
    Measurable fun t => (actual a A g m n (u t)).factor W i := by
  let l := block 1 (rep i)
  let Y := lifted 1 (rep i) W
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  have hr : Reads l u := by
    intro y hy
    refine hu (euclid y) ⟨rep i,by rwa [reduce_rep],fun j => ?_⟩
    simp only [Nat.cast_one,one_mul]
    exact mem_cube.mp (cb_sub_cube (cubeInterior_subset_cb l hy)) j
  have H := A.trace_bound (X := {l}) (i := 1) (by simp [l,block])
  have ht : Regular (stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g m n) Y l) :=
    H.extract_regular A.J.D P.odd _ Y _
  exact (measurable_const.add (hr.apply ht)).cexp

lemma Sees.v (hu : Sees u X) {i : Site (a*P.L)} (hi : parent a P.L i ∈ X) :
    Measurable fun t => (actual a A g m n (u t)).v i := by
  have he : Sees (fun t => down P.L ε (u t)) {i} := by
    intro x hx
    have hy : ({i} : Finset _).image (parent a P.L) ⊆ X := by simpa
    exact measurable_const.mul (hu _ (rescale_region P.odd.pos (region_parent P.odd hy hx)))
  exact he.bare _ _ _ (mem_singleton_self _)

lemma Sees.p (hu : Sees u X) {i : Site (a*P.L)} (hi : parent a P.L i ∈ X) :
    Measurable fun t : α × Sm => (actual a A g m n (u t.1)).p i t.2 := by
  have hy : ({i} : Finset _).image (parent a P.L) ⊆ X := by simpa
  exact ((hu.down_add P.odd ε hy).bare _ _ _ (mem_singleton_self _)).sub
    ((hu.v A g m n hi).comp measurable_fst)

end
end ConformalPhi4.Volume
