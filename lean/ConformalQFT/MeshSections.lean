import ConformalQFT.MeshPairs
import ConformalQFT.MeshCoefficients
import ConformalQFT.MeshPowerSum
import ConformalPhi4.BMSExtractionGeometry

/-! The section of one ordered-pair support at its first site.
The second site can be summed over all displacements after summing
over the small polymers at the first block. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped SchwartzMap Real FourierTransform
open private connected_pair from ConformalPhi4.BMSExtractionGeometry
noncomputable section
set_option maxHeartbeats 1200000

def rowSites (H i : ℕ) (W : Finset Blk) (x : Site) :=
  (region H W).filter fun y => pairSupport H i (x,y) = W

def rowIntegral (H i : ℕ) (v : Site → ℝ) (W : Finset Blk) (x : Site) :=
  (∑ y ∈ rowSites H i W x, v (x-y)) / (H:ℝ)^3

variable {H L i σ : ℕ} {l : Blk} {hσ : 2 ≤ σ} {W : Finset Blk} {x y : Site}

lemma row_mem (hH : Odd H) : y ∈ rowSites H i W x ↔ (x,y) ∈ pairs H i W := by
  rw [rowSites,Finset.mem_filter]
  refine ⟨fun h => (pairs_mem hH _).mpr h.2,fun h => ?_⟩
  exact ⟨(Finset.mem_product.mp (Finset.mem_filter.mp h).1).2,(pairs_mem hH _).mp h⟩

lemma support_small (hH : Odd H) (hl : 0 < L) (hx : x ∈ sites H l.pos)
    (hxy : ‖point H (x-y)‖ < 1) : pairSupport H l.lev (x,y) ∈ sm L l := by
  have a : siteBlock H l.lev x = l := Blk.ext rfl ((mem_sites_iff_index hH _ _).mp hx)
  let b := siteBlock H l.lev y
  have hb : y ∈ sites H b.pos := (mem_sites_iff_index hH _ _).mpr rfl
  have ht : Tch L l b := by
    change Tch L ⟨l.lev,l.pos⟩ ⟨l.lev,b.pos⟩
    rw [tch_same hl]
    intro j
    rw [point_sub] at hxy
    have hd : |point H x j - point H y j| < 1 :=
      (PiLp.norm_apply_le (point H x - point H y) j).trans_lt hxy
    have ha : |point H x j - (l.pos j:ℝ)| < 1/2 := (in_block hH _ _).mp hx j
    have hc : |point H y j - (b.pos j:ℝ)| < 1/2 := (in_block hH _ _).mp hb j
    rw [abs_lt] at hd ha hc
    have h : |(l.pos j : ℝ) - b.pos j| < 2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have h' : |l.pos j - b.pos j| < 2 := by exact_mod_cast h
    omega
  change ({siteBlock H l.lev x,b} : Finset Blk) ∈ _
  rw [a,mem_sm_iff hl]
  refine ⟨⟨connected_pair ht,?_⟩,Finset.card_le_two.trans (by decide),by simp⟩
  intro u hu
  rcases (show u = l ∨ u = b by simpa using hu) with rfl|rfl <;> rfl

lemma displacements (E : Finset Site) (x : Site) (v : Site → ℝ) :
    (∑ y ∈ E, v (x-y)) = ∑ z ∈ E.image (fun y => x-y), v z :=
  (Finset.sum_image (fun _ _ _ _ h => sub_right_inj.mp h)).symm

theorem sum_rows (hH : Odd H) (hl : 0 < L) (hx : x ∈ sites H l.pos)
    {v : Site → ℝ} (hv : ∀ z, 1 ≤ ‖point H z‖ → v z = 0) :
    ∑ W ∈ sm L l, rowIntegral H l.lev v W x = (∑' z, v z) / (H:ℝ)^3 := by
  let S := sm L l
  let r := fun W => rowSites H l.lev W x
  have hd : (S : Set (Finset Blk)).PairwiseDisjoint r := by
    intro U _ V _ hne
    refine Finset.disjoint_left.mpr fun y hy hz => hne ?_
    exact (Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hz).2
  simp only [rowIntegral,← Finset.sum_div]
  rw [← Finset.sum_biUnion hd,displacements]
  congr 1
  symm
  refine tsum_eq_sum fun z hz => hv z (le_of_not_gt fun hu => hz ?_)
  have he : x-(x-z) = z := sub_sub_cancel _ _
  refine Finset.mem_image.mpr ⟨x-z,Finset.mem_biUnion.mpr ⟨_,?_,(row_mem hH).mpr
    ((pairs_mem hH _).mpr rfl)⟩,he⟩
  exact support_small hH hl hx (by rwa [he])

lemma pairs_sum (hH : Odd H) (hw : ∀ l ∈ W, l.lev = i) (f : Site × Site → ℂ) :
    (∑ z ∈ pairs H i W, f z) =
      ∑ l ∈ W, ∑ x ∈ sites H l.pos, ∑ y ∈ rowSites H i W x, f (x,y) := by
  rw [← region_sum hH hw (fun x => ∑ y ∈ rowSites H i W x, f (x,y))]
  have hm : ∀ z ∈ pairs H i W, Prod.fst z ∈ region H W :=
    fun _ h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_nbij' Prod.snd (fun y => (x,y)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,rfl⟩ := Finset.mem_filter.mp h
    exact (row_mem hH).mpr ha
  · exact fun y h => Finset.mem_filter.mpr ⟨(row_mem hH).mp h,rfl⟩
  · rintro ⟨a,b⟩ h
    exact Prod.ext (Finset.mem_filter.mp h).2.symm rfl
  · rintro ⟨a,b⟩ h
    exact congrArg f (Prod.ext (Finset.mem_filter.mp h).2 rfl)

lemma meshPotential_single (H : ℕ) (g m : ℂ) (c : ℝ) (φ : BMS.Field σ hσ {l}) :
    meshPotential H ∅ g m c φ = (∑ x ∈ sites H l.pos,
      onsite g m c (blockValue φ (point H x).ofLp)) / (H:ℂ)^3 := by
  have hu : (Finset.univ : Finset (↥({l} : Finset Blk))) = {⟨l,Finset.mem_singleton_self l⟩} := by
    ext b; simp [Subtype.ext_iff,Finset.mem_singleton.mp b.property]
  simp only [meshPotential,hu,Finset.sum_singleton,sampleSet,Finset.sdiff_empty]
  rfl

def qVacuum (H : ℕ) (v : ℕ → Site → ℝ) (g : ℂ) (W : Finset Blk) (l : Blk) :=
  (∑ x ∈ sites H l.pos, 12 * g^2 * (rowIntegral H l.lev (v 4) W x : ℂ)) / (H:ℂ)^3

def meshExtractQ (H : ℕ) (v : ℕ → Site → ℝ) (g : ℂ) (c : ℝ) (W : Finset Blk)
    (φ : BMS.Field σ hσ {l}) :=
  (∑ x ∈ sites H l.pos, onsite (36*(rowIntegral H l.lev (v 2) W x:ℂ)*g^2)
    (48*(rowIntegral H l.lev (v 3) W x:ℂ)*g^2) c (blockValue φ (point H x).ofLp)) /
      (H:ℂ)^3 + qVacuum H v g W l

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s : ℝ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hB hF hn in
lemma sum_added_rows (he : s ∈ Ioc (3/4:ℝ) (4/5)) (ho : Odd L)
    (k j : ℕ) (hx : x ∈ sites (L^(k+1)) l.pos) :
    (∑ W ∈ sm L l, rowIntegral (L^(k+1)) l.lev (added F s L k j) W x) =
      localIntegral F s L k j := by
  refine sum_rows ho.pow ho.pos hx (fun z hz => added_support hB hF hn he
    (by exact_mod_cast ho.pos) k j ?_)
  rw [point,Nat.cast_pow] at hz
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/32 < 1) hz

include hB hF hn in
theorem extractQ_sum (he : s ∈ Ioc (3/4:ℝ) (4/5)) (ho : Odd L) (k : ℕ) (g : ℂ)
    (c : ℝ) (φ : BMS.Field σ hσ {l}) :
    let H := L^(k+1)
    let v := added F s L k
    (∑ W ∈ sm L l, (meshExtractQ H v g c W φ - qVacuum H v g W l)) =
      meshPotential H ∅ ((a₂ F s L k:ℂ)*g^2) ((a₃ F s L k:ℂ)*g^2) c φ := by
  intro H v
  simp only [meshExtractQ,add_sub_cancel_right,meshPotential_single,← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have h (j : ℕ) : (∑ W ∈ sm L l, (rowIntegral H l.lev (v j) W x:ℂ)) =
      (localIntegral F s L k j:ℂ) := by
    rw [← Complex.ofReal_sum,sum_added_rows hB hF hn he ho k j hx]
  simp only [onsite,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,h,a₂,a₃]
  push_cast
  rfl

include hB hF hn in
theorem vacuum_sum (he : s ∈ Ioc (3/4:ℝ) (4/5)) (ho : Odd L) (k : ℕ) (g : ℂ) (l : Blk) :
    (∑ W ∈ sm L l, qVacuum (L^(k+1)) (added F s L k) g W l) =
      12*g^2*(localIntegral F s L k 4:ℂ) := by
  have hh : ((L^(k+1):ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ ho.pos.ne')
  unfold qVacuum
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← Complex.ofReal_sum]
  rw [Finset.sum_congr rfl (fun x hx =>
    sum_added_rows hB hF hn he ho k 4 (l := l) (x := x) hx),Finset.sum_const,volume ho.pow,
    nsmul_eq_mul,Nat.cast_pow _ 3,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  field_simp

end
end ConformalQFT.Lattice.Mesh
