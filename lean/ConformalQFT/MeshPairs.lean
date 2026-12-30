import ConformalQFT.MeshPotential
import ConformalQFT.MeshKernels
import ConformalQFT.MeshDyadic
import ConformalPhi4.BMS.QBound

/-! Ordered pairs of mesh sites classified by their block support.
The diagonal is present, and the mesh spacing is the lower cutoff in
all three singular weights. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open Classical
open scoped ContDiff SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1500000

abbrev Kernels := Fin 3 → Site → ℂ

def siteBlock (H i : ℕ) (z : Site) : Blk := ⟨i,blockIndex H z⟩
def pairSupport (H i : ℕ) (z : Site × Site) : Finset Blk :=
  {siteBlock H i z.1,siteBlock H i z.2}
def pairs (H i : ℕ) (X : Finset Blk) :=
  ((region H X) ×ˢ (region H X)).filter fun z => pairSupport H i z = X

def radius (H : ℕ) (z : Site) := cutRadius (H:ℝ)⁻¹ z

def KernelBound (H : ℕ) (A : ℝ) (w : Kernels) :=
  ∀ (p : Fin 3) (z : Site), (1 ≤ ‖point H z‖ → w p z = 0) ∧
    radius H z ^ kernelExponent p * ‖w p z‖ ≤ A

def CovBound (H : ℕ) (A : ℝ) (C : Site → ℝ) :=
  ∀ z, |C z| ≤ A ∧ |C 0 - C z| ≤ A * ‖point H z‖^2

def wickPair (w : Kernels) (C : Site → ℝ) (z : Site) (u v : ℝ) : ℂ :=
  8 * w 0 z * (W33 u v (C 0) (C z) : ℂ) -
  18 * w 1 z * (W22 u v (C 0) (C z) : ℂ) -
  24 * w 2 z * (W11 u v (C 0) (C z) : ℂ)

variable {L H i σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

def readSite (H : ℕ) (φ : BMS.Field σ hσ X) (z : Site) :=
  fieldValue φ (point H z).ofLp

def pairValue (H : ℕ) (w : Kernels) (C : Site → ℝ)
    (φ : BMS.Field σ hσ X) (z : Site × Site) :=
  wickPair w C (z.1-z.2) (readSite H φ z.1) (readSite H φ z.2)

def meshQ (H L i : ℕ) (g : ℂ) (C : Site → ℝ) (w : Kernels)
    (φ : BMS.Field σ hσ X) : ℂ :=
  if IsPoly L i X then
    g^2 * (∑ z ∈ pairs H i X, pairValue H w C φ z) / (H:ℂ)^6
  else 0

@[simp] lemma meshQ_zero (H L i : ℕ) (g : ℂ) (C : Site → ℝ) (φ : BMS.Field σ hσ X) :
    meshQ H L i g C 0 φ = 0 := by simp [meshQ,pairValue,wickPair]

lemma siteBlock_mem (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i) (z : Site) :
    siteBlock H i z ∈ X ↔ z ∈ region H X := by
  simp only [region,Finset.mem_biUnion,mem_sites_iff_index hH]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨x,hx',he⟩ => (show x = siteBlock H i z from
    Blk.ext (hx x hx') he.symm) ▸ hx'⟩

lemma siteBlock_point (hH : Odd H) (i : ℕ) (z : Site) :
    (point H z).ofLp ∈ cb (siteBlock H i z) :=
  point_in_cb hH _ ((mem_sites_iff_index hH _ _).mpr rfl)

lemma pairs_mem (hH : Odd H) (z : Site × Site) :
    z ∈ pairs H i X ↔ pairSupport H i z = X := by
  unfold pairs
  rw [Finset.mem_filter]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  subst X
  have h (w : Site) (hw : siteBlock H i w ∈ pairSupport H i z) :
      w ∈ region H (pairSupport H i z) :=
    Finset.mem_biUnion.mpr ⟨_,hw,(mem_sites_iff_index hH _ _).mpr rfl⟩
  exact Finset.mem_product.mpr ⟨h _ (by simp [pairSupport]),h _ (by simp [pairSupport])⟩

lemma pairs_small {z : Site × Site} (hz : z ∈ pairs H i X) : X.card ≤ 2 := by
  unfold pairs at hz
  rw [← (Finset.mem_filter.mp hz).2,pairSupport]
  exact (Finset.card_insert_le ..).trans (by simp)

lemma meshQ_large (hn : 2 < X.card) (H L i : ℕ) (g : ℂ) (C : Site → ℝ) (w : Kernels) :
    meshQ (hσ := hσ) (X := X) H L i g C w = fun _ => 0 := by
  have he : pairs H i X = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hn.not_ge (pairs_small h)
  funext φ
  simp [meshQ,he]

lemma pair_in_tX (hH : Odd H) {z : Site × Site} (hz : z ∈ pairs H i X) :
    ((point H z.1).ofLp,(point H z.2).ofLp) ∈ tX X := by
  rw [← (pairs_mem hH z).mp hz]
  exact ⟨_,Finset.mem_insert_self ..,_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    siteBlock_point hH i _,siteBlock_point hH i _,fun _ h => by simpa [pairSupport] using h⟩

lemma point_sub (H : ℕ) (z w : Site) : point H (z-w) = point H z - point H w := by
  rw [point,point,point,← smul_sub]
  congr 1
  ext j
  exact Int.cast_sub (z j) (w j)

lemma radius_pos (hH : Odd H) (z : Site) : 0 < radius H z :=
  (inv_pos.mpr (show (0:ℝ) < H by exact_mod_cast hH.pos)).trans_le (le_max_right ..)

lemma point_le_radius (H : ℕ) (z : Site) : ‖point H z‖ ≤ radius H z := le_max_left ..

lemma element_le {x : Blk} (hH : Odd H) {z : Site} (hz : z ∈ sites H x.pos)
    (φ : BMS.Field σ hσ X) (hp : IsPoly L i X) (hx : x ∈ X) :
    |readSite H φ z| ≤ directionNorm σ hσ X φ := by
  have h := point_in_cb hH x hz
  rw [readSite,QEstimate.inside hp ⟨x,hx⟩ h]
  exact trace_le_direction _ _ _ (cb_sub_cube h)

lemma slope_bound (hH : Odd H) (hl : 0 < L) (hp : IsPoly L i X)
    {z : Site × Site} (hz : z ∈ pairs H i X) (φ : BMS.Field σ hσ X) :
    |readSite H φ z.1 - readSite H φ z.2| ≤
      6 * directionNorm σ hσ X φ * radius H (z.1-z.2) := by
  let p := ((point H z.1).ofLp,(point H z.2).ofLp)
  have h := QEstimate.slope_le hl hp (pair_in_tX hH hz) φ
  have hd : ‖QEstimate.delta p‖ ≤ radius H (z.1-z.2) := by
    apply (QEstimate.norm_le_euc _).trans
    change ‖point H z.1 - point H z.2‖ ≤ _
    rw [← point_sub]
    exact point_le_radius _ _
  by_cases he : QEstimate.delta p = 0
  · have hv := sub_eq_zero.mp he
    change (point H z.1).ofLp = (point H z.2).ofLp at hv
    rw [readSite,readSite,hv,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _)) (radius_pos hH _).le
  change ‖QEstimate.slope φ p‖ ≤ _ at h
  rw [QEstimate.slope,QEstimate.read,QEstimate.read,norm_div,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg (norm_nonneg _),
    div_le_iff₀ (norm_pos_iff.mpr he)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (by norm_num) (apply_nonneg _ _)))

end
end ConformalQFT.Lattice.Mesh
