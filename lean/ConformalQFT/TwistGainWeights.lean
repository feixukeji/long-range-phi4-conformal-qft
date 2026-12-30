import ConformalQFT.TwistGainPotential
import ConformalQFT.TwistGainScale

/-! The fine tilde weight. Its value at zero is close to one uniformly
in the mesh. For rescaled couplings we use the amplitude change `L²`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (along down reg parent children upper lower rep)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
attribute [local irreducible] System.run Shell.covariance

def amp (L : ℕ) := (L:ℝ)^2
def rate (S : System) := (S.L:ℝ)^(-scalingDimension S.ε)
def rad (S : System) (x : ℝ) := activityRadius S.c x

variable {A x g m : ℝ} {S : System} {k : ℕ}

/-- Scalar restrictions used in the estimates for one step. -/
structure Params (hA : 1 ≤ A) (S : System) (x g m : ℝ) (k : ℕ) : Prop where
  eps : S.ε ∈ Ioc (0:ℝ) (1/5)
  ratio : (S.L:ℝ)^S.ε ≤ 4/3
  kap : 0 < S.κ
  width : S.c ∈ Ioc 0 (radiusCap hA/2)
  small : x ∈ Ioc (0:ℝ) 1
  cap : x*(amp S.L)^4 ≤ couplingCap hA
  origin : x*(6*A^2 + A) ≤ 1/2048
  real : x/2 ≤ (S.run g m k).g.re
  quart : ‖(S.run g m k).g‖ ≤ 2*x
  mass : ‖(S.run g m k).m‖ ≤ x
  cov : |C S (k+1) 0| ≤ A

variable {hA : 1 ≤ A} (P : Params hA S x g m k)

lemma amp_one (S : System) : 1 ≤ amp S.L := one_le_pow₀ (by exact_mod_cast S.odd.pos)
lemma rate_pos (S : System) : 0 < rate S :=
  Real.rpow_pos_of_pos (by exact_mod_cast S.odd.pos) _

include P

lemma Params.pos : 0 < rad S x :=
  mul_pos P.width.1 (Real.rpow_pos_of_pos P.small.1 _)

lemma Params.width_two : x*(2*rad S x)^4 ≤ (radiusCap hA)^4 := by
  rw [mul_pow,mul_left_comm,rad,BMS.Order.radius_fourth P.small.1,← mul_pow]
  exact pow_le_pow_left₀ (by have := P.width.1; positivity) (by linarith [P.width.2]) _

lemma Params.ct : |b S k| ≤ A := by
  have hd : 0 ≤ d S := by rw [d,Contour.dimension]; unfold scalingDimension; linarith [P.eps.2]
  rw [b,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast S.odd.pos) (by linarith))).trans P.cov

lemma Params.scaled :
    x/2 ≤ (coupling S g m k).re ∧ ‖coupling S g m k‖ ≤ 3*x ∧
    ‖scalePower S.L (d S) 2 * (S.run g m k).m‖ ≤ x * (amp S.L)^2 := by
  have hp : 1 ≤ (S.L:ℝ) := by exact_mod_cast S.odd.pos
  have he := P.eps
  have h₁ := Real.one_le_rpow hp he.1.le
  have h₂ : (S.L:ℝ)^(3-2*scalingDimension S.ε) ≤ (amp S.L)^2 := by
    rw [amp,← pow_mul,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp (by unfold scalingDimension; push_cast; linarith [he.2])
  simp only [coupling,scalePower,d,Contour.dimension,Nat.cast_ofNat,
    BMS.Order.StepReg.scale_four,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg S.L) _)]
  refine ⟨P.real.trans (le_mul_of_one_le_left (by linarith [P.real,P.small.1]) h₁),?_,?_⟩
  · exact (mul_le_mul P.ratio P.quart (norm_nonneg _) (by norm_num)).trans
      (by linarith [P.small.1])
  exact (mul_le_mul h₂ P.mass (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _)

omit P in
def tilde (S : System) (g m : ℝ) (k : ℕ) {N : ℕ} (Y : Finset (Volume.Site N)) (φ : Sm) :=
  ∏ i ∈ Y, siteWeight N (depth S k) (S.run g m k).g (S.run g m k).m (b S k) φ i

variable {N : ℕ} [NeZero N]

lemma fine_jet {Y : Finset (Volume.Site N)} (φ f : Sm) (hf : Dir (rad S x) Y f)
    (i : Volume.Site N) (hi : i ∈ Y) :
    let U := fun t : ℝ => siteWeight N (depth S k) (S.run g m k).g (S.run g m k).m
      (b S k) (φ+t • f) i
    ContDiff ℝ 9 U ∧ Jn 9 U 0 ≤ 2 := by
  intro U
  let z := Volume.block 0 (rep i)
  let R := restrictSmooth 6 (by decide) {z}
  have hv : directionNorm 6 (by decide) {z} (R f) ≤ 2*rad S x := by
    refine directionNorm_restrict_le _ (by linarith [P.pos]) fun y hy => ?_
    rw [Finset.mem_singleton.mp hy]
    exact (hf.2 (rep i) (by rwa [Volume.reduce_rep])).trans (by linarith [P.pos])
  have hh := stable_line hA (show Odd (depth S k) from S.odd.pow) ∅
    (amp_one S) P.small.1 P.cap P.real (P.quart.trans (by linarith [P.small.1]))
    (P.mass.trans (le_mul_of_one_le_right P.small.1.le (one_le_pow₀ (amp_one S))))
    P.ct (by linarith [P.pos] : 0 < 2*rad S x) P.width_two (R φ) (R f) hv
  have he : U = fun t : ℝ => Complex.exp (-meshPotential (depth S k) ∅
      (S.run g m k).g (S.run g m k).m (b S k) (R φ + t • R f)) := by
    funext t
    rw [← map_smul,← map_add]
    rfl
  rw [he]
  exact ⟨hh.1,hh.2.trans ((mul_le_of_le_one_right (by positivity) (decay_one P.small.1 _ _ _)).trans_eq
    (by rw [Finset.card_singleton,pow_one]))⟩

lemma tilde_bound (Y : Finset (Volume.Site N)) :
    NineBound (rad S x) (4*S.κ) Y (tilde S g m k Y) (2^Y.card) := by
  intro φ _ f hf
  let U := fun (i : Volume.Site N) (t : ℝ) => siteWeight N (depth S k)
    (S.run g m k).g (S.run g m k).m (b S k) (φ+t • f) i
  have hd (i) (hi : i ∈ Y) : ContDiff ℝ 9 (U i) := (fine_jet P φ f hf i hi).1
  refine ⟨contDiff_prod hd,(Jn_prod_le Y hd 0).trans ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (reg_one (by linarith [P.kap] : 0 ≤ 4*S.κ) Y φ))
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Jn_nonneg ..) (fun i hi => (fine_jet P φ f hf i hi).2)

omit P [NeZero N] in
private lemma block_zero {M : ℕ} (hM : Odd M) (g m : ℂ) (c : ℝ) (l : Blk) :
    blockWeight M g m c 0 l = Complex.exp (-onsite g m c 0) := by
  have hp : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.pos.ne'
  rw [blockWeight,meshPotential_single]
  have he (z) (hz : z ∈ sites M l.pos) :
      blockValue (restrictSmooth 6 (by decide) {l} 0) (point M z).ofLp = 0 :=
    sampleValue_smooth hM 0 ⟨l,Finset.mem_singleton_self l⟩ hz
  rw [Finset.sum_congr rfl (fun z hz => congrArg (onsite g m c) (he z hz)),
    Finset.sum_const,Mesh.volume hM,nsmul_eq_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero 3 hp)]

omit [NeZero N] in
lemma tilde_zero {Y : Finset (Volume.Site N)} (hy : Y.card = 1) :
    ‖1 - tilde S g m k Y 0‖ ≤ 1/1024 := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hy
  let z := onsite (S.run g m k).g (S.run g m k).m (b S k) 0
  have hb := P.ct
  have hh : ‖z‖ ≤ 1/2048 := by
    have h₁ : ‖(wick4 (b S k) 0 : ℂ)‖ ≤ 3*A^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,show wick4 (b S k) 0 = 3*(b S k)^2 by simp [wick4],
        abs_of_nonneg (by positivity : 0 ≤ 3*(b S k)^2)]
      exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2)
        (by norm_num : (0:ℝ) ≤ 3)
    have h₂ : ‖(wick2 (b S k) 0 : ℂ)‖ ≤ A := by simpa [wick2] using hb
    unfold z onsite
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul P.quart h₁ (norm_nonneg _) (by linarith [P.small.1]))
      (mul_le_mul P.mass h₂ (norm_nonneg _) P.small.1.le)).trans (by linarith [P.origin])
  rw [tilde,Finset.prod_singleton,siteWeight,block_zero (show Odd (depth S k) from S.odd.pow),
    norm_sub_rev]
  exact (Complex.norm_exp_sub_one_le (show ‖-z‖ ≤ 1 by rw [norm_neg]; linarith)).trans
    (by rw [norm_neg]; linarith)

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
