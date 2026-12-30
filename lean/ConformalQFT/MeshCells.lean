import ConformalQFT.MeshSections
import ConformalQFT.MeshEvaluate
import ConformalPhi4.BMSScale

/-! Midpoint sums on the actual half-open blocks. Rounding to the
nearest mesh site preserves membership in each block, including on the
lower face. The same holds on the ordered pair domains. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000

def nearest (H : ℕ) (x : E3) : Site := fun i => ⌊x i * H + 1/2⌋
def snap (H : ℕ) (x : E3) : E3 := (point H (nearest H x)).ofLp
def cellSet (H : ℕ) (z : Site) : Set E3 := {x | nearest H x = z}
def nearestPair (H : ℕ) (p : E3 × E3) := (nearest H p.1,nearest H p.2)

variable {H i : ℕ} {a : Blk} {X : Finset Blk} {z : Site}

lemma nearest_meas (H : ℕ) : Measurable (nearest H) := by unfold nearest; fun_prop
lemma cell_meas (H : ℕ) (z : Site) : MeasurableSet (cellSet H z) :=
  (nearest_meas H) (measurableSet_singleton z)

lemma cell_iff (hH : 0 < H) (x : E3) (z : Site) :
    x ∈ cellSet H z ↔ ∀ i, x i ∈ Ico (((z i:ℝ)-1/2)/H) (((z i:ℝ)+1/2)/H) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  change nearest H x = z ↔ _
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [nearest,Int.floor_eq_iff,mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma cell_volume (hH : 0 < H) (z : Site) :
    (MeasureTheory.volume : Measure E3) (cellSet H z) = ENNReal.ofReal ((H:ℝ)⁻¹^3) := by
  have he : cellSet H z =
      univ.pi (fun i => Ico (((z i:ℝ)-1/2)/H) (((z i:ℝ)+1/2)/H)) := by
    ext x
    simp only [cell_iff hH,Set.mem_pi,mem_univ,forall_const]
  rw [he,volume_pi_pi]
  simp only [Real.volume_Ico,← sub_div,show ∀ x : ℝ, x+1/2-(x-1/2) = 1 from fun _ => by ring]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_div,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (H:ℝ)⁻¹)]

lemma snap_dist (hH : 0 < H) (x : E3) : ‖snap H x - x‖ ≤ (H:ℝ)⁻¹ := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi := (cell_iff hH x (nearest H x)).mp rfl i
  change ‖(H:ℝ)⁻¹*(nearest H x i:ℝ) - x i‖ ≤ _
  rw [Real.norm_eq_abs,← div_eq_inv_mul,abs_le]
  rw [mem_Ico,sub_div,add_div] at hi
  rw [← one_div]
  have he : (1:ℝ)/2/H ≤ 1/H := div_le_div_of_nonneg_right (by norm_num) hp.le
  constructor <;> linarith [hi.1,hi.2]

lemma snap_limit {α : Type} {l : Filter α} {H : α → ℕ} (hH : Tendsto H l atTop) (x : E3) :
    Tendsto (fun i => snap (H i) x) l (𝓝 x) := by
  have ht : Tendsto (fun i => (H i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hH
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((hH.eventually (eventually_gt_atTop 0)).mono fun _ hi => snap_dist hi x)
    ht.inv_tendsto_atTop)

lemma nearest_mem (hH : Odd H) (a : Blk) (x : E3) :
    nearest H x ∈ sites H a.pos ↔ x ∈ cb a := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  have hh : (H:ℝ) = 2*((H/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show H = 2*(H/2)+1 by obtain ⟨j,hj⟩ := hH; omega)
  rw [mem_sites]
  refine forall_congr' fun i => ?_
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  have hf (t : ℝ) (y : ℤ) : ⌊t⌋ ≤ y ↔ t < (y:ℝ)+1 := by
    rw [← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    rfl
  rw [nearest,Int.le_floor,hf]
  simp only [Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  have h₁ : (a.pos i:ℝ)-1/2 ≤ x i ↔ ((a.pos i:ℝ)-1/2)*H ≤ x i*H :=
    (mul_le_mul_iff_left₀ hp).symm
  have h₂ : x i < (a.pos i:ℝ)+1/2 ↔ x i*H < ((a.pos i:ℝ)+1/2)*H :=
    (mul_lt_mul_iff_left₀ hp).symm
  rw [h₁,h₂]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma snap_mem (hH : Odd H) {x : E3} (hx : x ∈ cb a) : snap H x ∈ cb a :=
  point_in_cb hH a ((nearest_mem hH a x).mpr hx)

lemma nearest_site (hH : Odd H) {x : E3} (hx : x ∈ cb a) (ha : a.lev = i) :
    siteBlock H i (nearest H x) = a :=
  Blk.ext ha.symm ((mem_sites_iff_index hH _ _).mp ((nearest_mem hH a _).mpr hx))

lemma nearest_pairs (hH : Odd H) (hx : ∀ a ∈ X, a.lev = i) (p : E3 × E3) :
    nearestPair H p ∈ pairs H i X ↔ p ∈ tX X := by
  rw [pairs_mem hH]
  constructor
  · intro h
    have ha (x : E3) : x ∈ cb (siteBlock H i (nearest H x)) :=
      (nearest_mem hH _ _).mp ((mem_sites_iff_index hH _ _).mpr rfl)
    rw [← h]
    exact ⟨_,Finset.mem_insert_self ..,_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      ha p.1,ha p.2,fun _ h => by simpa [pairSupport,nearestPair] using h⟩
  · rintro ⟨a,ha,b,hb,h₁,h₂,h⟩
    rw [nearestPair,pairSupport,nearest_site hH h₁ (hx a ha),nearest_site hH h₂ (hx b hb)]
    ext y
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact ⟨by rintro (rfl|rfl) <;> assumption,h y⟩

private lemma finite_fibres {Y Z : Type} [MeasurableSpace Y] (μ : Measure Y)
    (S : Finset Z) (f : Y → Z) (a : Z → ℂ) {r : ℝ}
    (hm : ∀ z, MeasurableSet {x | f x = z})
    (hv : ∀ z, μ {x | f x = z} = ENNReal.ofReal r) (hr : 0 ≤ r) :
    (∫ x in {x | f x ∈ S}, a (f x) ∂μ) = (r:ℂ) * ∑ z ∈ S, a z := by
  let A (z) := {x | f x = z}
  have hd : (↑S : Set Z).PairwiseDisjoint A := by
    intro u _ v _ h
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => h (Eq.trans (Eq.symm h₁) h₂)
  have he : {x | f x ∈ S} = ⋃ z ∈ S, A z := by ext x; simp [A]
  have hi (z) : IntegrableOn (fun x => a (f x)) (A z) μ :=
    (integrableOn_const (C := a z) (by rw [show μ (A z) = _ from hv z]; finiteness)).congr_fun
      (fun _ h => congrArg a (Eq.symm h)) (hm z)
  rw [he,integral_biUnion_finset S (s := A) (fun z _ => hm z) hd (fun z _ => hi z),Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [setIntegral_congr_fun (hm z) (g := fun _ => a z) (fun _ h => congrArg a h),
    setIntegral_const,measureReal_def,hv,ENNReal.toReal_ofReal hr,Complex.real_smul]

lemma block_sum (hH : Odd H) (a : Blk) (f : Site → ℂ) :
    (∑ z ∈ sites H a.pos, f z)/(H:ℂ)^3 = ∫ x in cb a, f (nearest H x) := by
  have h := finite_fibres (MeasureTheory.volume : Measure E3) (sites H a.pos)
    (nearest H) f (cell_meas _) (cell_volume hH.pos) (by positivity)
  rw [show {x | nearest H x ∈ sites H a.pos} = cb a from Set.ext (nearest_mem hH a)] at h
  rw [h,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,inv_pow,div_eq_inv_mul]

lemma pair_sum (hH : Odd H) (hx : ∀ a ∈ X, a.lev = i) (f : Site × Site → ℂ) :
    (∑ z ∈ pairs H i X, f z)/(H:ℂ)^6 = ∫ p in tX X, f (nearestPair H p) := by
  have he (z : Site × Site) : {p | nearestPair H p = z} = cellSet H z.1 ×ˢ cellSet H z.2 := by
    ext p
    simp [nearestPair,Prod.ext_iff,cellSet]
  have hm (z) : MeasurableSet {p | nearestPair H p = z} := by
    rw [he]; exact (cell_meas ..).prod (cell_meas ..)
  have hvol (z) : MeasureTheory.volume {p | nearestPair H p = z} =
      ENNReal.ofReal ((H:ℝ)⁻¹^6) := by
    rw [he,Measure.volume_eq_prod,Measure.prod_prod,cell_volume hH.pos,cell_volume hH.pos,
      ← ENNReal.ofReal_mul (by positivity),← pow_add]
  have h := finite_fibres MeasureTheory.volume (pairs H i X) (nearestPair H) f hm hvol (by positivity)
  rw [show {p | nearestPair H p ∈ pairs H i X} = tX X from Set.ext (nearest_pairs hH hx)] at h
  rw [h,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,inv_pow,div_eq_inv_mul]

end
end ConformalQFT.Lattice.Mesh
