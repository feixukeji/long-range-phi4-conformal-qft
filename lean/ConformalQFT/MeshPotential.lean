import ConformalQFT.MeshPointwise
import ConformalQFT.MeshChildren
import ConformalPhi4.BMS.TaylorField
import ConformalPhi4.BMS.Potential
import ConformalPhi4.WardActivityPull

/-! Local potentials with the mesh measure. `Y` is the finite set of
deleted sites. Every term sees the continuous trace on its own block. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1400000

variable {H i L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}

def active (H : ℕ) (Y : Finset Site) (X : Finset Blk) :=
  (X.filter fun x => (sampleSet H Y x).Nonempty).card

def sampleValue (H : ℕ) (φ : BMS.Field σ hσ X) (x : X) (z : Site) :=
  fieldTrace φ x (zeroIndex 2) (point H z).ofLp

def onsite (g m : ℂ) (c t : ℝ) := g * (wick4 c t : ℂ) + m * (wick2 c t : ℂ)

def meshPotential (H : ℕ) (Y : Finset Site) (g m : ℂ) (c : ℝ)
    (φ : BMS.Field σ hσ X) : ℂ :=
  ∑ x : X, (∑ z ∈ sampleSet H Y x.val, onsite g m c (sampleValue H φ x z)) / (H:ℂ)^3

def localDifference {x : Blk} (H : ℕ) (g m : ℂ) (c ct : ℝ) (ζ φ : BMS.Field σ hσ {x}) :=
  Complex.exp (-meshPotential H ∅ g m c (ζ+φ)) - Complex.exp (-meshPotential H ∅ g m ct φ)

lemma remaining_eq (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i) (Y : Finset Site) :
    remaining H Y X = ((region H X \ Y).card:ℝ) / (H:ℝ)^3 := by
  let f (z : Site) := if z ∈ Y then (0:ℝ) else 1
  have he (E : Finset Site) : (∑ z ∈ E, f z) = ((E \ Y).card:ℝ) := by
    rw [Finset.sdiff_eq_filter,← Finset.sum_boole]
    exact Finset.sum_congr rfl fun z _ => by unfold f; split_ifs <;> simp_all
  rw [remaining,Finset.sum_coe_sort X (fun x => ((sampleSet H Y x).card:ℝ)/(H:ℝ)^3),
    ← Finset.sum_div,← he,region_sum hH hx]
  simp only [sampleSet,he]

lemma remaining_half (hL : Odd L) (hL' : 3 ≤ L) (hH : Odd H)
    (hz : ∀ z ∈ Z, z.lev = i+1) (hne : Z.Nonempty)
    (hx : ∀ x ∈ X, x.lev = i) (h8 : X.card ≤ 8) :
    1/2 ≤ remaining (H*L) (region H X) Z := by
  rw [remaining_eq (hH.mul hL) hz]
  refine le_trans ?_ (remaining_card hL hH hz hx h8)
  have hc : (1:ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hl : (3:ℝ)^3 ≤ (L:ℝ)^3 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL') _
  have hle : 8/(L:ℝ)^3 ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

lemma sampleValue_smooth (hH : Odd H) (φ : Sm) (x : X) {z : Site} (hz : z ∈ sites H x.val.pos) :
    sampleValue H (restrictSmooth σ hσ X φ) x z = (φ : E3 → ℝ) (point H z).ofLp := by
  rw [sampleValue,trace_restrictSmooth φ x _ (cb_sub_cube (point_in_cb hH x.val hz)),
    show (zeroIndex 2).val = 0 from rfl,pa_zero]

lemma sampleValue_add (hH : Odd H) (φ ψ : BMS.Field σ hσ X) (x : X)
    {z : Site} (hz : z ∈ sites H x.val.pos) :
    sampleValue H (φ+ψ) x z = sampleValue H φ x z + sampleValue H ψ x z :=
  trace_sum φ ψ x _ (cb_sub_cube (point_in_cb hH x.val hz))

lemma sampleValue_smul (hH : Odd H) (t : ℝ) (φ : BMS.Field σ hσ X) (x : X)
    {z : Site} (hz : z ∈ sites H x.val.pos) :
    sampleValue H (t • φ) x z = t * sampleValue H φ x z :=
  trace_scale t φ x _ (cb_sub_cube (point_in_cb hH x.val hz))

lemma sampleValue_clm (hH : Odd H) (hs : 4 ≤ σ) (x : X)
    {z : Site} (hz : z ∈ sites H x.val.pos) :
    ∃ A : BMS.Field σ hσ X →L[ℝ] ℝ, ∀ φ, A φ = sampleValue H φ x z := by
  let T : BMS.Field σ hσ X →ₗ[ℝ] ℝ := {
    toFun φ := sampleValue H φ x z
    map_add' φ ψ := sampleValue_add hH φ ψ x hz
    map_smul' t φ := sampleValue_smul hH t φ x hz }
  obtain ⟨C,_,hC⟩ := trace_bound_uniform (hσ := hσ) (X := X) hs
  exact ⟨T.mkContinuous C fun φ =>
    (trace_le_direction φ x (zeroIndex 2) (cb_sub_cube (point_in_cb hH x.val hz))).trans (hC φ),
    fun _ => rfl⟩

lemma potential_smooth (hH : Odd H) (hs : 4 ≤ σ) (Y : Finset Site) (g m : ℂ) (c : ℝ) :
    ContDiff ℝ ∞ (meshPotential H Y g m c (hσ := hσ) (X := X)) := by
  unfold meshPotential
  refine ContDiff.sum fun x _ => ContDiff.div_const (ContDiff.sum fun z hz => ?_) _
  obtain ⟨A,hA⟩ := sampleValue_clm hH hs (hσ := hσ) x (Finset.mem_sdiff.mp hz).1
  simp_rw [← hA]
  unfold onsite wick4 wick2
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

lemma meshPotential_smoothField (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i)
    (g m : ℂ) (c : ℝ) (φ : Sm) :
    meshPotential H ∅ g m c (restrictSmooth σ hσ X φ) =
      (∑ z ∈ region H X, onsite g m c ((φ : E3 → ℝ) (point H z).ofLp)) / (H:ℂ)^3 := by
  rw [meshPotential,← Finset.sum_div,region_sum hH hx,← Finset.sum_coe_sort X]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sampleSet,Finset.sdiff_empty]
  exact Finset.sum_congr rfl fun z hz => congrArg _ (sampleValue_smooth hH φ x hz)

end
end ConformalQFT.Lattice.Mesh
