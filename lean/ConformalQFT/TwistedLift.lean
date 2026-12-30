import ConformalQFT.TwistedNoise
import ConformalPhi4.Volume.Nonwinding

/-! Exact agreement of the twisted and whole-space interpolated noise
on a lift. An image making a nonzero contribution to a stencil forces
contact of the corresponding coarse cells, including the mesh margin. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ProbabilityTheory Set ConformalPhi4 Flow Flow.FC BMS
open Volume (InBox Adj Lift reduce observe liftedRegion)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false

def boxSize (a L k : ℕ) := a*L*L^k

variable {a L : ℕ} (ha : Odd a) (ho : Odd L)

include ha ho in
lemma box_odd (k : ℕ) : Odd (boxSize a L k) := (ha.mul ho).mul ho.pow

include ha in
lemma box_big (L k : ℕ) : (L:ℝ)^(k+1) ≤ boxSize a L k := by
  rw [boxSize,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,pow_succ']
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha.pos)) (by positivity)

include ho in
lemma box_scale (a k : ℕ) : (a:ℝ)*L = spacing L k * boxSize a L k := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  rw [spacing,boxSize,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_left_comm,inv_mul_cancel₀
    (by positivity),mul_one]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 43 ≤ L)

def boxNoise (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (F : ℝ → ℝ) (s : ℝ)
    (ha : Odd a) (ho : Odd L) (k : ℕ) : Measure Sm :=
  twistedNoise hs (box_odd ha ho k) (spacing L k) (twistedStep F s L (boxSize a L k) k)

instance box_probability (F : ℝ → ℝ) (s : ℝ) (k : ℕ) :
    IsProbabilityMeasure (boxNoise hs F s ha ho k) := by unfold boxNoise; infer_instance

lemma box_twisted (F : ℝ → ℝ) (s : ℝ) (k : ℕ) :
    ∀ᵐ φ ∂boxNoise hs F s ha ho k, twistedField ((a:ℝ)*L) φ :=
  noise_twisted hs (box_odd ha ho k) (by have := ho.pos; unfold spacing; positivity)
    (box_scale ho a k) _

include hB hF hn he in
lemma box_covariance (k : ℕ) (x y : R3) :
    (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂boxNoise hs F s ha ho k) =
      liftCov K (spacing L k) (twistedStep F s L (boxSize a L k) k) x y :=
  twisted_values hs (box_odd ha ho k) _
    (twistedStep_pos hB hF hn ⟨he.1,by linarith [he.2]⟩ (by exact_mod_cast ho.pos)
      (box_odd ha ho k) (box_big ha L k)) (period_shift _ _) _ _

include hs hB hF he hl in
lemma image_edge {x y : R3} {u v : Site} (hx : InBox L u x) (hy : InBox L v y)
    {k : ℕ} {z t : Site} (hz : coeff K (spacing L k) x z ≠ 0)
    (ht : coeff K (spacing L k) y t ≠ 0) {w : Site}
    (hw : Shell.fluctuation F s ((3-2*s)/2) L k (z-t-boxSize a L k • w) ≠ 0) :
    ∀ i, |u i - v i - (a:ℤ)*w i| ≤ 1 := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hL' : (43:ℝ) ≤ L := by exact_mod_cast hl
  let d := spacing L k
  have hd : 0 < d := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hL) _)
  have hd' : d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hr := le_of_not_gt (fun h => hw (Shell.fluctuation_range hB hF
    (show s ∈ Ioo (0:ℝ) 1 from ⟨by linarith [he.1],by linarith [he.2]⟩)
    _ hL k _ h))
  let b := z-t-boxSize a L k • w
  have hb : ‖d • embed b‖ ≤ (L:ℝ)/32 := by
    rw [norm_smul_of_nonneg hd.le]
    refine (mul_le_mul_of_nonneg_left ((embed_le _).trans hr) hd.le).trans_eq ?_
    rw [pow_succ,← mul_div_assoc,← mul_assoc,show d*(L:ℝ)^k = 1 from
      inv_mul_cancel₀ (pow_pos (zero_lt_one.trans_le hL) k).ne',one_mul]
  intro i
  have h₁ : |x i-d*(z i:ℝ)| < 20*d := (PiLp.norm_apply_le (x-d • embed z) i).trans_lt
    (coeff_near hs hd hz)
  have h₂ : |y i-d*(t i:ℝ)| < 20*d := (PiLp.norm_apply_le (y-d • embed t) i).trans_lt
    (coeff_near hs hd ht)
  have h₃ : |d * (b i:ℝ)| ≤ (L:ℝ)/32 := (PiLp.norm_apply_le (d • embed b) i).trans hb
  have heq : d * (b i:ℝ) = d * z i - d * t i - (a:ℝ)*L*w i := by
    have h : d*(boxSize a L k:ℝ) = (a:ℝ)*L := by
      simp only [d,spacing,boxSize,Nat.cast_mul,Nat.cast_pow]
      field_simp
    change d * ((z i-t i-boxSize a L k • w i : ℤ):ℝ) = _
    rw [nsmul_eq_mul]
    push_cast
    rw [mul_sub,mul_sub,← mul_assoc d (boxSize a L k:ℝ),h]
  rw [heq] at h₃
  have h₄ : |(L:ℝ)*((u i:ℝ)-v i-a*w i)| < L*2 := by
    rw [abs_lt] at h₁ h₂ ⊢
    obtain ⟨_,_⟩ := abs_le.mp (hx i)
    obtain ⟨_,_⟩ := abs_le.mp (hy i)
    rw [abs_le] at h₃
    constructor <;> linarith
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h₄
  have h₅ : |u i - v i - (a:ℤ)*w i| < 2 :=
    by exact_mod_cast lt_of_mul_lt_mul_left h₄ (Nat.cast_nonneg L)
  omega

include hB hF hn he hl in
lemma box_zero (k : ℕ) {X Y : Finset (Volume.Site a)} (hap : Polymer.Apart Adj X Y)
    {x y : R3} (hx : x ∈ Volume.region L X) (hy : y ∈ Volume.region L Y) :
    (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂boxNoise hs F s ha ho k) = 0 := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  rw [box_covariance ha ho hs hB hF hn he,liftCov]
  refine (tsum_congr (g := fun _ => (0:ℝ)) fun z => ?_).trans tsum_zero
  refine (tsum_congr (g := fun _ => (0:ℝ)) fun t => ?_).trans tsum_zero
  by_cases hz : coeff K (spacing L k) x z = 0
  · rw [hz,zero_mul,zero_mul]
  by_cases ht : coeff K (spacing L k) y t = 0
  · rw [ht,mul_zero,zero_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [twistedStep,period]
  refine (tsum_congr (g := fun _ => (0:ℝ)) fun w => mul_eq_zero_of_right _ ?_).trans tsum_zero
  by_contra h
  exact hap _ hu _ hv fun i => ⟨_,image_edge hs hB hF he hl hx hy hz ht h i,by simp [reduce]⟩

include hB hF hn he hl in
lemma box_lift (hsize : 3 ≤ a) (k : ℕ) {X : Finset (Volume.Site a)}
    {f : Volume.Site a → Volume.Grid} (h : Lift X f)
    {x y : R3} (hx : x ∈ liftedRegion L X f) (hy : y ∈ liftedRegion L X f) :
    (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂boxNoise hs F s ha ho k) =
      liftCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k) x y := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  rw [box_covariance ha ho hs hB hF hn he,liftCov,liftCov]
  refine tsum_congr fun z => tsum_congr fun t => ?_
  by_cases hz : coeff K (spacing L k) x z = 0
  · rw [hz,zero_mul,zero_mul,zero_mul]
  by_cases ht : coeff K (spacing L k) y t = 0
  · rw [ht,mul_zero,zero_mul,zero_mul]
  congr 1
  rw [twistedStep,period,tsum_eq_single (0:Site)]
  · simp
  intro w hw
  refine mul_eq_zero_of_right _ ?_
  by_contra hn'
  have hc := image_edge hs hB hF he hl hx hy hz ht hn'
  have hadj : Adj u v := by
    rw [← h.sectionOn u hu,← h.sectionOn v hv]
    exact fun i => ⟨_,hc i,by simp [reduce]⟩
  apply hw
  funext i
  have hp := abs_le.mp (hc i)
  have hq := abs_le.mp (h.edges _ hu _ hv hadj i)
  have hlt : |(a:ℤ)*w i| < a := by rw [abs_lt]; omega
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hlt
  change w i = 0
  by_contra hnw
  exact hlt.not_ge (le_mul_of_one_le_right (Nat.cast_nonneg _) (abs_pos.mpr hnw))

end
end ConformalQFT.Lattice.Mesh
