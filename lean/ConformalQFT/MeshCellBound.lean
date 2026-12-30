import ConformalQFT.MeshCells
import ConformalQFT.MeshPairJets

/-! The pointwise pair estimate extends to every pair of cells, with
a common integrable bound on each fixed ordered-pair domain. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500
set_option Elab.async false

variable {H L i : ℕ} {X : Finset Blk} {w : Kernels} {A R : ℝ} {C : Site → ℝ}

lemma pair_bound (hH : Odd H) (hl : 0 < L) (hx : IsPoly L i X)
    (ha : 1 ≤ A) (hw : KernelBound H A w) (hc : CovBound H A C)
    (hR : 1 ≤ R) (φ : Patch X) (hφ : directionNorm 6 (by decide) X φ ≤ R)
    {p : Site × Site} (hp : p ∈ pairs H i X) :
    ‖pairValue H w C φ p‖ ≤ pairMajorant H (p.1-p.2) * (QEstimate.base 0 A ^ 100 * R^6) := by
  have hb : 24*A ≤ QEstimate.base 0 A := le_add_of_nonneg_right (by positivity)
  let s : QEstimate.Scale (Patch X) := ⟨directionNorm 6 (by decide) X,φ,1,0,
    QEstimate.base 0 A,R,by linarith,by norm_num; linarith,hR,hφ,hR⟩
  obtain ⟨f,hf,h⟩ := Q.normalized_poly hH hl hx (trace_bound_uniform (by decide : 4 ≤ 6))
    ha hw hc (s := s) rfl hb
  let z : Q.Samples H i X := ⟨p,hp⟩
  have htop := (Measure.ae_count_iff.mp (QEstimate.ae_top (f φ))) z
  rw [Measure.ae_count_iff.mp (hf φ) z] at htop
  have hnorm : ‖f φ‖ ≤ QEstimate.base 0 A ^ 100 * R^6 := by
    have h₀ := h.bound 0 (Nat.zero_le _) Fin.elim0 (fun j => Fin.elim0 j)
    rw [iteratedFDeriv_zero_apply] at h₀
    exact h₀
  have he := Q.factorization hH (zero_le_one.trans ha) hw 1 C φ z
  have hH' : (H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.pos.ne'
  rw [Q.weight,one_pow,one_mul,one_mul,div_mul_eq_mul_div] at he
  have hval := (div_left_inj' (pow_ne_zero 6 hH')).mp he
  change ‖pairValue H w C φ z.val‖ ≤ _
  rw [← hval,norm_mul,Complex.norm_real,Real.norm_of_nonneg (majorant_nonneg hH _)]
  exact mul_le_mul_of_nonneg_left (htop.trans hnorm) (majorant_nonneg hH _)

lemma cell_separation (hH : Odd H) (p : E3 × E3) :
    ‖p.1-p.2‖ ≤ 3*radius H (nearest H p.1 - nearest H p.2) := by
  let z := nearest H p.1 - nearest H p.2
  have h : ‖snap H p.1-snap H p.2‖ ≤ radius H z := by
    refine le_trans ?_ (point_le_radius H z)
    unfold z
    rw [point_sub]
    exact QEstimate.norm_le_euc _
  have h₁ : ‖p.1 - snap H p.1‖ ≤ radius H z := by
    rw [norm_sub_rev]
    exact (snap_dist hH.pos _).trans (le_max_right ..)
  have h₂ : ‖snap H p.2 - p.2‖ ≤ radius H z := (snap_dist hH.pos _).trans (le_max_right ..)
  change _ ≤ 3*radius H z
  exact (norm_sub_le_norm_sub_add_norm_sub _ (snap H p.1) _).trans (by
    linarith only [h₁,h₂,h,norm_sub_le_norm_sub_add_norm_sub (snap H p.1) (snap H p.2) p.2])

def envelope (p : E3 × E3) := (3:ℝ)^(11/4:ℝ) * (1 + nk (p.1-p.2))

lemma pair_envelope (hH : Odd H) (p : E3 × E3) (he : ∀ j, (p.1-p.2) j ≠ 0) :
    pairMajorant H (nearest H p.1 - nearest H p.2) ≤ envelope p := by
  have hp : 0 < ‖p.1-p.2‖ := norm_pos_iff.mpr (fun h => he 0 (by rw [h]; rfl))
  have hnk := nk_nonneg (p.1-p.2)
  unfold pairMajorant envelope
  split
  swap
  · positivity
  have hs : ‖p.1-p.2‖ ^ (-(11/4):ℝ) ≤ 1 + nk (p.1-p.2) := by
    rcases lt_or_ge ‖p.1-p.2‖ 1 with h | h
    · exact (le_nk he h le_rfl).trans (le_add_of_nonneg_left zero_le_one)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)).trans
        (le_add_of_nonneg_right hnk)
  have hd := (div_le_iff₀' (by norm_num : (0:ℝ) < 3)).mpr (cell_separation hH p)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num : -(11/4:ℝ) ≤ 0)).trans ?_
  rw [Real.div_rpow hp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    div_inv_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

lemma finite_pair_domain (X : Finset Blk) :
    IsFiniteMeasure ((MeasureTheory.volume : Measure (E3 × E3)).restrict (tX X)) := by
  have hs : tX X ⊆ cbU X ×ˢ cbU X := by
    rintro p ⟨a,ha,b,hb,h₁,h₂,_⟩
    exact ⟨Set.mem_biUnion ha h₁,Set.mem_biUnion hb h₂⟩
  have hf := ((cbU_vol X).trans_lt (ENNReal.natCast_lt_top X.card)).ne
  refine isFiniteMeasure_restrict.mpr ((measure_mono hs).trans_lt ?_).ne
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hf hf)

lemma envelope_int (X : Finset Blk) : IntegrableOn envelope (tX X) := by
  have := finite_pair_domain X
  exact ((integrable_const (1:ℝ)).add (kern_int X)).const_mul _

theorem spread_bound (hH : Odd H) (hl : 0 < L) (hx : IsPoly L i X)
    (ha : 1 ≤ A) (hw : KernelBound H A w) (hc : CovBound H A C)
    (hR : 1 ≤ R) (φ : Patch X) (hφ : directionNorm 6 (by decide) X φ ≤ R) :
    ∀ᵐ p ∂((MeasureTheory.volume : Measure (E3 × E3)).restrict (tX X)),
      ‖pairValue H w C φ (nearestPair H p)‖ ≤ envelope p * (QEstimate.base 0 A ^ 100 * R^6) := by
  filter_upwards [ae_restrict_mem (tX_meas X),ae_restrict_of_ae Flow.ae_ne] with p hp he
  exact (pair_bound hH hl hx ha hw hc hR φ hφ ((nearest_pairs hH hx.2 p).mpr hp)).trans
    (mul_le_mul_of_nonneg_right (pair_envelope hH p he) (by positivity))

end
end ConformalQFT.Lattice.Mesh
