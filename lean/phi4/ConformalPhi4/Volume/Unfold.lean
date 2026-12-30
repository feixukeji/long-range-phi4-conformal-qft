import ConformalPhi4.Volume.First

/-! Unfolding a block whose image may meet both ends of the centred cell. -/
open MeasureTheory Set Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC DCutoff Tiling Classical

variable {a : ℕ}

def boxAt (b : Grid) : Set R3 := {x | nearest x = b}

lemma mem_boxAt {b : Grid} {x : R3} :
    x ∈ boxAt b ↔ WithLp.ofLp x ∈ cb (block 0 b) := by
  change nearest x = b ↔ ∀ i, (b i : ℝ)-1/2 ≤ x i ∧ x i < b i + 1/2
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [nearest,Int.floor_eq_iff]
  constructor <;> intro h <;> constructor <;> linarith

lemma measurable_boxAt (b : Grid) : MeasurableSet (boxAt b) := by
  rw [show boxAt b = WithLp.ofLp ⁻¹' cb (block 0 b) from Set.ext (fun _ => mem_boxAt)]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable (cb_meas _)

lemma cell_meas (a : ℝ) : MeasurableSet (cell a) := by
  simp only [cell,ofPred_forall]
  exact MeasurableSet.iInter fun i => (show Continuous fun x : R3 => x i by fun_prop).measurable
    measurableSet_Ico

lemma nearest_shift (a : ℕ) (x : R3) (z : Grid) (i) :
    nearest (x + shift a z) i = nearest x i + (a:ℤ)*z i := by
  change ⌊x i + (a:ℝ)*(z i:ℝ) + 1/2⌋ = ⌊x i + 1/2⌋ + (a:ℤ)*z i
  rw [← Int.floor_add_intCast,add_right_comm]
  push_cast
  rfl

def piece (a : ℕ) (b z : Grid) :=
  cell a ∩ (fun x => x + shift a z) ⁻¹' boxAt b

def piece' (a : ℕ) (b z : Grid) :=
  (fun x => x - shift a z) ⁻¹' cell a ∩ boxAt b

lemma piece_meas (a : ℕ) (b z : Grid) : MeasurableSet (piece a b z) :=
  (cell_meas _).inter ((measurable_id.add_const _ ) (measurable_boxAt _))

lemma piece'_meas (a : ℕ) (b z : Grid) : MeasurableSet (piece' a b z) :=
  ((measurable_id.sub_const _) (cell_meas _)).inter (measurable_boxAt _)

theorem pieces (a : ℕ) (b : Grid) : ⋃ z, piece a b z = cell a ∩ tile (reduce a b) := by
  ext x
  constructor
  · intro h
    obtain ⟨z,hc,hz⟩ := mem_iUnion.mp h
    refine ⟨hc,?_⟩
    change nearest (x+shift a z) = b at hz
    change reduce a (nearest x) = reduce a b
    rw [← hz]
    funext i
    simp [reduce,nearest_shift]
  · rintro ⟨hc,ht⟩
    change reduce a (nearest x) = reduce a b at ht
    have h (i) := (ZMod.intCast_eq_intCast_iff (nearest x i) (b i) a).mp (congrFun ht i)
    choose z hz using fun i => Int.modEq_iff_add_fac.mp (h i)
    exact mem_iUnion.mpr ⟨z,hc,funext fun i => (nearest_shift a x z i).trans (hz i).symm⟩

lemma piece_disjoint (ha : 0 < a) (b : Grid) : Pairwise (Function.onFun Disjoint (piece a b)) := by
  intro z w hzw
  refine Set.disjoint_left.mpr fun x hx hy => hzw ?_
  have he : nearest (x+shift a z) = nearest (x+shift a w) :=
    Eq.trans (show nearest (x+shift a z) = b from hx.2) (Eq.symm hy.2)
  funext i
  have h := congrFun he i
  rw [nearest_shift,nearest_shift] at h
  exact mul_left_cancel₀ (by positivity : (a:ℤ) ≠ 0) (add_left_cancel h)

lemma cell_index (ha : 0 < a) (x : R3) (z : Grid) :
    x - shift a z ∈ cell a ↔ z = fun i => ⌊(x i + (a:ℝ)/2)/a⌋ := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  change (-((a:ℝ)/2) ≤ x i - a * (z i:ℝ) ∧ x i - a * (z i:ℝ) < a/2) ↔ _
  rw [eq_comm,Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> intro h <;> constructor <;> linarith

lemma pieces' (ha : 0 < a) (b : Grid) : ⋃ z, piece' a b z = boxAt b := by
  ext x
  simp only [mem_iUnion,piece',mem_inter_iff,mem_preimage,cell_index ha]
  exact ⟨fun ⟨_,_,hx⟩ => hx,fun hx => ⟨_,rfl,hx⟩⟩

lemma piece'_disjoint (ha : 0 < a) (b : Grid) :
    Pairwise (Function.onFun Disjoint (piece' a b)) := by
  intro z w hzw
  exact Set.disjoint_left.mpr fun x hx hy => hzw (((cell_index ha x z).mp hx.1).trans
    ((cell_index ha x w).mp hy.1).symm)

theorem unfold_tile (ha : 0 < a) (b : Grid) {u : R3 → ℝ} (hu : Continuous u)
    (hp : ∀ x z, u (x + shift a z) = u x) :
    (∫ x in cell a ∩ tile (reduce a b), u x) = ∫ x in boxAt b, u x := by
  have hi : IntegrableOn u (⋃ z, piece a b z) := by
    rw [pieces]; exact (cell_integrable hu a).mono_set inter_subset_left
  have hi' : IntegrableOn u (⋃ z, piece' a b z) := by
    rw [pieces' ha]
    refine (hu.continuousOn.integrableOn_compact
      ((cube_compact b).image (PiLp.continuous_toLp 2 _))).mono_set ?_
    intro x hx
    exact ⟨WithLp.ofLp x,cb_sub_cube (mem_boxAt.mp hx),rfl⟩
  rw [← pieces,← pieces' ha,integral_iUnion (piece_meas a b) (piece_disjoint ha b) hi,
    integral_iUnion (piece'_meas a b) (piece'_disjoint ha b) hi']
  refine tsum_congr fun z => ?_
  rw [← integral_indicator (piece_meas a b z),← integral_indicator (piece'_meas a b z)]
  conv_rhs => rw [← integral_add_right_eq_self _ (shift a z)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Set.indicator,hp]
    exact if_congr (by simp only [piece,piece',mem_inter_iff,mem_preimage,add_sub_cancel_right]) rfl rfl)

theorem action_block (ha : 0 < a) {φ : Sm} (hp : φ ∈ periodicSet a)
    (g m c : ℝ) (b : Grid) :
    action g m c φ (reduce a b) =
      ∫ y in cb (block 0 b), g * wick4 c ((φ : E3 → ℝ) y) + m * wick2 c ((φ : E3 → ℝ) y) := by
  rw [action,unfold_tile ha b (density_cont ..) (fun x z => by simp [density,hp x z]),
    ← integral_indicator (measurable_boxAt _),← integral_indicator (cb_meas _),← int_R3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Set.indicator,density,eval]
  exact if_congr mem_boxAt rfl rfl

open BMS

theorem potential_block {σ : ℕ} (hσ : 2 ≤ σ) (φ : Sm)
    (g m c : ℝ) (l : Blk) :
    potential Set.univ g m c (restrictSmooth σ hσ {l} φ) =
      ((∫ y in cb l, g * wick4 c ((φ : E3 → ℝ) y) + m * wick2 c ((φ : E3 → ℝ) y) : ℝ) : ℂ) := by
  let b := fun z : Blk => (∫ y in cb z, g * wick4 c ((φ : E3 → ℝ) y) +
    m * wick2 c ((φ : E3 → ℝ) y))
  have he : ((∫ y in cb l, g * wick4 c ((φ : E3 → ℝ) y) + m * wick2 c ((φ : E3 → ℝ) y) : ℝ) : ℂ) =
      ∑ z : ({l} : Finset Blk), (b z.val : ℂ) := by
    rw [Finset.sum_coe_sort {l} (fun z => (b z : ℂ)),Finset.sum_singleton]
  rw [he,potential]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold b
  rw [univ_inter,← integral_complex_ofReal]
  refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
  have h := trace_restrictSmooth (hσ := hσ) φ z (zeroIndex 2) (cb_sub_cube hy)
  rw [show pa (zeroIndex 2).val φ = φ from pa_zero _] at h
  simp only [h,Complex.ofReal_add,Complex.ofReal_mul]

theorem potential_action {σ : ℕ} (hσ : 2 ≤ σ) (ha : 0 < a) {φ : Sm} (hp : φ ∈ periodicSet a)
    (g m c : ℝ) (l : Blk) :
    potential Set.univ g m c (restrictSmooth σ hσ {l} φ) =
      (action g m c φ (reduce a l.pos) : ℂ) := by
  rw [potential_block,action_block ha hp]
  rfl

theorem bare_potential {σ : ℕ} (hσ : 2 ≤ σ) (ha : 0 < a) {φ : Sm} (hp : φ ∈ periodicSet a)
    (g m c : ℝ) (l : Blk) :
    bare g m c φ (reduce a l.pos) =
      Complex.exp (-potential Set.univ g m c (restrictSmooth σ hσ {l} φ)) := by
  rw [potential_action hσ ha hp,bare,Complex.ofReal_exp,Complex.ofReal_neg]

end
end ConformalPhi4.Volume
