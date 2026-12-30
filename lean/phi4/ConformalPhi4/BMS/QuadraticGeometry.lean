import ConformalPhi4.BMS.QuadraticPair

/-! 半开块构成的点对分割。对有序点对，支集恰为两个端点所在块的集合。 -/
open MeasureTheory Finset Filter
open scoped Pointwise
namespace ConformalPhi4.BMS.Order.Interpolation.Quad
open Flow Flow.FC Tiling Classical QEstimate Moment Extraction
open private cb_unique connected_pair from ConformalPhi4.BMSExtractionGeometry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option Elab.async false
variable {σ L i : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {a b : Blk} {z : Pair}

def index (L : ℕ) (Z : Finset Blk) :=
  (polys (kids L (nb Z))).filter (fun X => X.image (up (L := L)) = Z)

lemma mem_index (ho : Odd L) (hz : IsPoly L 1 Z) :
    X ∈ index L Z ↔ X.image (up (L := L)) = Z := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_polys.mpr ⟨?_,?_⟩,h⟩⟩
  · intro x hx
    exact (mem_kids ho (i := 0) (nb_lev hz.2)).mpr (self_nb _ (h ▸ mem_image_of_mem _ hx))
  · exact image_nonempty.mp (h.symm ▸ hz.1.1)

lemma level (hz : IsPoly L 1 Z) (he : X.image (up (L := L)) = Z) :
    ∀ x ∈ X, x.lev = 0 := fun _ h => Nat.succ.inj (hz.2 _ (he ▸ mem_image_of_mem _ h))

lemma exact_pair : z ∈ tX X ↔ ∃ a b, z ∈ rect a b ∧ X = {a,b} := by
  constructor
  · rintro ⟨a,ha,b,hb,hx,hy,h⟩
    exact ⟨a,b,⟨hx,hy⟩,subset_antisymm (fun x hx => by simpa using h x hx)
      (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩)⟩
  · rintro ⟨a,b,⟨hx,hy⟩,rfl⟩
    exact ⟨a,by simp,b,by simp,hx,hy,by simp⟩

lemma single_region (a : Blk) : tX {a} = rect a a := by
  ext z
  constructor
  · rintro ⟨u,hu,v,hv,hx,hy,_⟩
    rw [mem_singleton.mp hu] at hx; rw [mem_singleton.mp hv] at hy; exact ⟨hx,hy⟩
  · exact fun hz => exact_pair.mpr ⟨a,a,hz,by simp⟩

lemma double_region (a b : Blk) (hn : a ≠ b) : tX {a,b} = rect a b ∪ rect b a := by
  ext z
  constructor
  · rintro ⟨u,hu,v,hv,hx,hy,h⟩
    have ha := h a (by simp)
    have hb := h b (by simp)
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · contradiction
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
    · contradiction
  · rintro (h|h)
    · exact exact_pair.mpr ⟨a,b,h,rfl⟩
    · exact exact_pair.mpr ⟨b,a,h,pair_comm ..⟩

lemma disj (hx : ∀ x ∈ X, x.lev = i) (hy : ∀ y ∈ Y, y.lev = i) (hn : X ≠ Y) :
    Disjoint (tX X) (tX Y) := by
  refine Set.disjoint_left.mpr fun z hu hv => hn ?_
  obtain ⟨a,b,ha,rfl⟩ := exact_pair.mp hu
  obtain ⟨c,d,hc,rfl⟩ := exact_pair.mp hv
  rw [cb_unique ((hx a (by simp)).trans (hy c (by simp)).symm) ha.1 hc.1,
    cb_unique ((hx b (by simp)).trans (hy d (by simp)).symm) ha.2 hc.2]

lemma touch (hl : 0 < L) (hx : ∀ x ∈ X, x.lev = 0) (hz : z ∈ tX X)
    (hs : euclideanLength (delta z) < 1) : IsPoly L 0 X := by
  refine ⟨?_,hx⟩
  obtain ⟨a,b,⟨ha,hb⟩,rfl⟩ := exact_pair.mp hz
  apply connected_pair
  have hab := (hx a (by simp)).trans (hx b (by simp)).symm
  change Tch L ⟨a.lev,a.pos⟩ ⟨b.lev,b.pos⟩
  rw [hab,tch_same hl]
  intro j
  have hd := (norm_le_pi_norm (delta z) j).trans_lt ((norm_le_euc _).trans_lt hs)
  rw [Real.norm_eq_abs,delta,Pi.sub_apply,abs_lt] at hd
  have h₁ : (-2 : ℤ) < a.pos j - b.pos j := by exact_mod_cast (show
    (-2 : ℝ) < (a.pos j : ℝ) - (b.pos j : ℝ) by linarith [(ha j).2,(hb j).1,hd.1])
  have h₂ : a.pos j - b.pos j < (2 : ℤ) := by exact_mod_cast (show
    (a.pos j : ℝ) - (b.pos j : ℝ) < 2 by linarith [(ha j).1,(hb j).2,hd.2])
  exact abs_le.mpr ⟨by omega,by omega⟩

def cell (L : ℕ) (X : Finset Blk) := (L:ℝ)⁻¹ • tX X

lemma cell_meas (hl : 0 < L) (X : Finset Blk) : MeasurableSet (cell L X) :=
  (Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (by positivity) : Pair ≃ₜ Pair).toMeasurableEquiv.measurableSet_image.mpr
    (tX_meas _)

lemma cover (ho : Odd L) (hz : IsPoly L 1 Z) :
    tX Z = ⋃ X ∈ index L Z, cell L X := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  let q := up (L := L)
  ext z
  constructor
  · intro h
    obtain ⟨a,b,⟨ha,hb⟩,he⟩ := exact_pair.mp h
    have lift (x : E3) (a : Blk) (ha : x ∈ cb a) (hm : a ∈ Z) :
        ∃ u, q u = a ∧ (L:ℝ) • x ∈ cb u := by
      have ht : (L:ℝ) • x ∈ (L:ℝ) • cb a := ⟨x,ha,rfl⟩
      rw [FSp.smul_cb ho (hz.2 _ hm)] at ht
      obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp ht
      exact ⟨_,(Bulk.kids_one ho (hz.2 _ hm)).mp hu,hx⟩
    obtain ⟨u,hu,h₁⟩ := lift _ a ha (by rw [he]; simp)
    obtain ⟨v,hv,h₂⟩ := lift _ b hb (by rw [he]; simp)
    refine Set.mem_iUnion₂.mpr ⟨{u,v},(mem_index ho hz).mpr ?_,(L:ℝ) • z,
      exact_pair.mpr ⟨u,v,⟨h₁,h₂⟩,rfl⟩,inv_smul_smul₀ hp.ne' _⟩
    change image q _ = _
    rw [image_insert,image_singleton,hu,hv,he]
  · intro h
    obtain ⟨X,hX,w,hw,rfl⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨a,b,⟨ha,hb⟩,rfl⟩ := exact_pair.mp hw
    refine exact_pair.mpr ⟨q a,q b,⟨shrink_cb ho a ⟨_,ha,rfl⟩,shrink_cb ho b ⟨_,hb,rfl⟩⟩,?_⟩
    rw [← (mem_index ho hz).mp hX,image_insert,image_singleton]

lemma partition (ho : Odd L) (hz : IsPoly L 1 Z) {f : Pair → ℂ} (hi : IntegrableOn f (tX Z)) :
    ∑ X ∈ index L Z, (∫ z in cell L X, f z) = ∫ z in tX Z, f z := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  rw [cover ho hz] at hi ⊢
  symm
  refine integral_biUnion_finset _ (fun X _ => cell_meas ho.pos X) ?_
    (fun _ h => hi.mono_set (fun _ hx => Set.mem_iUnion₂.mpr ⟨_,h,hx⟩))
  intro X hX Y hY hn
  exact (disj (level hz ((mem_index ho hz).mp hX)) (level hz ((mem_index ho hz).mp hY)) hn).image
    ((Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (by positivity) : Pair ≃ₜ Pair).injective.injOn (s := Set.univ))
    (Set.subset_univ _) (Set.subset_univ _)

lemma scaling (hl : 0 < L) (A : Set Pair) (f : Pair → ℂ) {g : Pair → ℂ}
    (he : ∀ᵐ z ∂volume.restrict ((L:ℝ)⁻¹ • A), ((L:ℝ)^6 : ℝ) • g ((L:ℝ) • z) = f z) :
    (∫ z in A, g z) = ∫ z in (L:ℝ)⁻¹ • A, f z := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have : Measure.IsAddHaarMeasure (volume : Measure Pair) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [← integral_congr_ae he,integral_smul,Measure.setIntegral_comp_smul_of_pos volume g _ hp,
    smul_inv_smul₀ hp.ne',Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact (smul_inv_smul₀ (by positivity : (L:ℝ)^6 ≠ 0) _).symm

def background (L : ℕ) (ε : ℝ) (φ : Field σ hσ Z) (x : E3) :=
  (L:ℝ)^(-scalingDimension ε) * fieldValue φ ((L:ℝ)⁻¹ • x)

lemma shrink_val (ho : Odd L) (ε : ℝ) (hz : IsPoly L 1 Z)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (φ : Field σ hσ Z) (hx : IsPoly L i X)
    {x : E3} (ha : a ∈ X) (hy : x ∈ cb a) :
    fieldValue (shrinkField ho (scalingDimension ε) hu φ) x = background L ε φ x := by
  rw [inside hx ⟨_,ha⟩ hy,trace_shrinkField ho hu _ φ _ _ (cb_sub_cube hy),
    background,inside hz ⟨_,hu _ ha⟩ (shrink_cb ho a ⟨x,hy,rfl⟩)]
  simp only [show order (zeroIndex 2).val = 0 from rfl,Nat.cast_zero,sub_zero]

lemma val_block (hz : IsPoly L i Z) (φ : Field σ hσ Z) (ha : a ∈ Z)
    {x : E3} (hx : x ∈ cb a) :
    fieldValue φ x = blockValue (restrictField (singleton_subset_iff.mpr ha) φ) x := by
  rw [inside hz ⟨_,ha⟩ hx,blockValue,trace_restrictField _ _ _ _ (cb_sub_cube hx)]

lemma even (C : Sm) (he : EvenCov C) (x : E3) :
    (C:E3 → ℝ) (-x) = (C:E3 → ℝ) x := by
  have h : -x = reflectE 0 (reflectE 1 (reflectE 2 x)) := by
    ext j; fin_cases j <;> simp [reflectE_apply]
  rw [h,he,he,he]

lemma swap_region (X : Finset Blk) : Prod.swap ⁻¹' tX X = tX X := by
  have h (z : Pair) (hz : z ∈ tX X) : z.swap ∈ tX X := by
    obtain ⟨a,b,⟨ha,hb⟩,rfl⟩ := exact_pair.mp hz
    exact exact_pair.mpr ⟨b,a,⟨hb,ha⟩,pair_comm ..⟩
  ext z
  exact ⟨h z.swap,h z⟩

lemma value_rect (hz : IsPoly L i Z) (φ : Field σ hσ Z) (ha : a ∈ Z) (hb : b ∈ Z)
    {F : ℝ × ℝ × Pair → ℂ} (hF : Continuous F) :
    IntegrableOn (fun z => F (fieldValue φ z.1, fieldValue φ z.2, z)) (rect a b) := by
  let f := fieldTrace φ ⟨_,ha⟩ (zeroIndex 2)
  let g := fieldTrace φ ⟨_,hb⟩ (zeroIndex 2)
  have hf : ContinuousOn f (cube a.pos) := ((fieldHasTraces φ).1 _ _).1
  have hg : ContinuousOn g (cube b.pos) := ((fieldHasTraces φ).1 _ _).1
  have hi : IntegrableOn (fun z : Pair => F (f z.1,g z.2,z)) (rect a b) := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
      ((cube_compact a.pos).prod (cube_compact b.pos)) ?_)
      (fun _ h => ⟨cb_sub_cube h.1,cb_sub_cube h.2⟩)
    exact hF.comp_continuousOn ((hf.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      ((hg.comp continuous_snd.continuousOn (fun _ h => h.2)).prodMk continuousOn_id))
  refine hi.congr_fun (fun _ h => ?_) ((cb_meas a).prod (cb_meas b))
  rw [inside hz ⟨_,ha⟩ h.1,inside hz ⟨_,hb⟩ h.2]

lemma value_int (hz : IsPoly L i Z) (φ : Field σ hσ Z)
    {F : ℝ × ℝ × Pair → ℂ} (hF : Continuous F) :
    IntegrableOn (fun z => F (fieldValue φ z.1, fieldValue φ z.2, z)) (tX Z) := by
  refine IntegrableOn.mono_set (t := ⋃ a ∈ Z, ⋃ b ∈ Z, rect a b)
    (integrableOn_finset_iUnion.mpr fun _ ha =>
      integrableOn_finset_iUnion.mpr fun _ hb => value_rect hz φ ha hb hF) ?_
  rintro _ ⟨a,ha,b,hb,hx,hy,_⟩
  exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨b,hb,⟨hx,hy⟩⟩⟩

end
end ConformalPhi4.BMS.Order.Interpolation.Quad
