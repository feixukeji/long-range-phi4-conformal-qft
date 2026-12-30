import ConformalQFT.TwistedDirect

/-! Combine the principal and interaction bounds for the scalar
projection. Only the first few steps can have a noncentral anchor. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Local Carries reg down nextRegion regionAt block)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6700
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance meshPotential meshExtract
local instance (priority := high) transferEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {h κ d M A T : ℝ} {U V W : Activities a}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {ha : Odd a}
    {j : Sm → ℝ} {D : Finset Blk}

omit [NeZero a] in
lemma local_plus (hu : Local U) (hv : Local V) : Local (U+V) :=
  fun X => Subring.add_mem _ (hu X) (hv X)

omit [NeZero a] in
lemma local_minus (hu : Local U) (hv : Local V) : Local (U-V) :=
  fun X => Subring.sub_mem _ (hu X) (hv X)

lemma transfer_local {p : PairData (a*S.L)} (hw : Local p.2) (hj : Atomic D j M) :
    Local (transfer hs S g m k ha D j p).2 :=
  local_plus (local_minus (local_forward hs hw hj.exponent_meas)
    (smul_local (seed_local hs (torus_local S g m (k+1) hs ha) _ _) _))
    (smul_local (local_forward hs (seed_local hs (torus_local S g m k hs (ha.mul S.odd)) _ _)
      hj.error_meas) _)

lemma transfer_supported (hl : 1 < S.L) {p : PairData (a*S.L)}
    (hw : Supported p.2) (hd : IsPoly S.L 0 D) :
    Supported (transfer hs S g m k ha D j p).2 := by
  have hd' : IsPoly S.L 0 (nextRegion S.L D) :=
    isPoly_blockAtLayer S.odd.pos (Volume.cover_poly S.odd hd)
  intro X hx
  simp only [transfer,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    forward_supported hs hl hw _ X hx,seed_supported hs hl hd' _ X hx,
    forward_supported hs hl (seed_supported hs hl hd _) _ X hx,smul_zero,sub_zero,add_zero]

omit [NeZero a] in
lemma next_center (ho : Odd L) : nextRegion L center = center := by
  have h : ConformalPhi4.Lattice.par L (0 : Site) = 0 := by
    funext i
    have hp : (0:ℤ) < L := by exact_mod_cast ho.pos
    have hc : 2 * |(0:ℤ) - L * ConformalPhi4.Lattice.par L (0:Site) i| ≤ (L:ℤ) - 1 :=
      Tiling.par_bound ho (0:ℤ)
    rw [zero_sub,abs_neg,abs_mul,abs_of_pos hp] at hc
    by_contra hn
    have ht := Int.one_le_abs (show ConformalPhi4.Lattice.par L (0:Site) i ≠ 0 from hn)
    nlinarith
  rw [nextRegion,Volume.cover,center,image_singleton,image_singleton]
  exact congrArg (fun y => ({block 0 y} : Finset Blk)) h

lemma centered_cost {i : ℂ} {U' : Activities a}
    (hp : JetMass L h κ (U - i • V) (d/8))
    (hu : JetMass L h κ (U'-V) (1/16)) (hi : ‖i‖ ≤ d)
    (hw : JetMass L h κ (W-U) (d/16 + 2*T*M*d)) :
    JetMass L h κ (W-i • U') (d/4 + 2*T*M*d) := by
  have he := sub (add hw hp) (scale hu i)
  rw [show (W-U) + (U-i • V) - i • (U'-V) = W-i • U' by rw [smul_sub]; abel] at he
  exact enlarge he (by linarith only [hi])

lemma source_correction {W : Activities (a*S.L)} (hj : Atomic D j M) (hd : 0 ≤ d)
    (ht : 0 ≤ T) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (ht' : δ*T ≤ 1/16)
    (h₀ : ∀ X φ, twistedField a φ → direct hs S g m k ha (exponent j) W X φ =
      principal hs S g m k ha W X φ + direct hs S g m k ha (error j) W X φ)
    (h₁ : JetMass S.L h κ (forward hs S g m k ha (exponent j) W -
      direct hs S g m k ha (exponent j) W) (δ*T*(1+A*M)*d))
    (h₂ : JetMass S.L h κ (direct hs S g m k ha (error j) W) (T*(A*M)*d))
    (hA : 0 ≤ A) :
    JetMass S.L h κ (forward hs S g m k ha (exponent j) W - principal hs S g m k ha W)
      (d/16 + 2*(T*A)*M*d) := by
  refine congr_mass (enlarge (add h₁ h₂) ?_) ?_
  · have hm := hj.nonneg
    linarith only [mul_le_mul_of_nonneg_right ht' hd,
      mul_le_mul_of_nonneg_right hδ.2 (by positivity : 0 ≤ T*A*M*d)]
  intro X φ hφ
  simp only [Pi.add_apply,Pi.sub_apply,h₀ X φ hφ]
  ring

lemma scalar_step {p : PairData (a*S.L)} (hj : Atomic D j M) (hd : 0 ≤ d)
    (ht : 0 ≤ T) (hA : 0 ≤ A) {B : ℝ} (hb : 0 ≤ B)
    (he : JetMass S.L h κ (forward hs S g m k ha (exponent j) p.2) (T*(1+A*M)*d))
    (hu : JetMass S.L h κ (forward hs S g m k ha (error j)
      (seed hs S g m k (ha.mul S.odd) D 0)) (T*(A*M)*B))
    (hc : D = center →
      ‖projectValue hs S k ha p.2‖ ≤ d ∧
      JetMass S.L h κ (forward hs S g m k ha (exponent j) p.2 -
        projectValue hs S k ha p.2 • seed hs S g m (k+1) ha center 0) (d/4 + 2*(T*A)*M*d)) :
    let u := transfer hs S g m k ha D j p
    let R := T*(1+A*M)
    ‖u.1-p.1‖ ≤ d ∧ JetMass S.L h κ u.2
      ((if D = center then d/4 else R*d) + (2*T*A + T*A*B)*M*(d+‖p.1‖)) := by
  intro u R
  have hm := hj.nonneg
  have h₁ : 0 ≤ T*A*B*M*d := by positivity
  have h₂ : 0 ≤ 2*T*A*M*‖p.1‖ := by positivity
  have h₃ := scale hu p.1
  by_cases hD : D = center
  · obtain ⟨hi,hj'⟩ := hc hD
    have he' : nextRegion S.L D = center := hD ▸ next_center S.odd
    simp only [u,transfer,increment,if_pos hD,he',add_sub_cancel_left]
    exact ⟨hi,enlarge (add hj' h₃) (by linarith only [h₁,h₂])⟩
  simp only [u,transfer,increment,if_neg hD,zero_smul,sub_zero,add_zero,sub_self,norm_zero]
  exact ⟨hd,enlarge (add he h₃) (by
    unfold R
    linarith only [h₁,h₂,show 0 ≤ 2*T*A*M*d by positivity])⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
