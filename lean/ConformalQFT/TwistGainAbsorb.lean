import ConformalQFT.TwistGainUncovered

/-! One retained half-volume suffices on the central block. The quartic
decay pays for the absolute field and half of the regulator pays for
the variation of the field on the block. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (reg rep parent children upper lower down along)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
attribute [local instance high] siteEq
attribute [local irreducible] System.run Shell.covariance

variable {a : ℕ} [NeZero a] {S : System} [NeZero S.L] {A x g m κ : ℝ} {k : ℕ}
    {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*S.L))}
    {hA : 1 ≤ A} (P : Params hA S x g m k)

def fee (hk : 0 < κ) :=
  (pointwise_field_bound 1 6 (by decide) (κ/2) (1/4) (half_pos hk) (by norm_num)).choose

lemma fee_pos (hk : 0 < κ) : 0 < fee hk :=
  (pointwise_field_bound 1 6 (by decide) (κ/2) (1/4) (half_pos hk) (by norm_num)).choose_spec.1

def damp (S : System) (k : ℕ) (x : ℝ) (X : Finset (Volume.Site a))
    (Y : Finset (Volume.Site (a*S.L))) (φ : Sm) :=
  Real.exp (-(x/4)*fourth S k X Y φ)

omit [NeZero a] [NeZero S.L] in
lemma damp_le (hx : 0 < x) (φ : Sm) : damp S k x X Y φ ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (fourth_nn ..))

omit [NeZero S.L] in
include P in
lemma absorb (hl : 3 ≤ S.L) (hX : X = {0}) (hY : Y.card = 1) (φ : Sm) :
    (5 + size X φ / rad S x) * damp S k x X Y φ ≤
      (5 + fee P.kap / S.c) * reg (S.κ/2) X φ := by
  have he : blocks X = {upper rep (0 : Volume.Site a)} := by rw [blocks,hX,Finset.image_singleton]
  have hZ : IsPoly S.L 1 (blocks X) := by
    rw [he]
    exact BMS.Order.Interpolation.Quad.singleton_poly S.L _
  have hc : (blocks X).card ≤ 8 := by rw [he,Finset.card_singleton]; decide
  have hy : ∀ y ∈ below S.L Y, y.lev = 0 := by
    intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy; rfl
  have h8 : (below S.L Y).card ≤ 8 := Finset.card_image_le.trans (by omega)
  have ho : Odd (depth S k) := S.odd.pow
  have hv := remaining_half S.odd hl ho (i := 0) hZ.2 hZ.1.1 hy h8
  have h := (pointwise_field_bound 1 6 (by decide) (S.κ/2) (1/4) (half_pos P.kap)
    (by norm_num)).choose_spec.2 S.odd.pos hZ hc (ho.mul S.odd) _ hv x P.small (patch X φ) 1 le_rfl
  change size X φ ^ 1 ≤ fee P.kap * x^(-((1:ℕ):ℝ)/4) *
    Real.exp (1/4*x*fourth S k X Y φ) * largeReg (S.κ/2) (patch X φ) at h
  rw [pow_one,Nat.cast_one,neg_div,reg_patch] at h
  have hh := P.pos
  have ht : size X φ / rad S x * damp S k x X Y φ ≤
      fee P.kap / S.c * reg (S.κ/2) X φ := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hh.le)
      (show 0 ≤ damp S k x X Y φ from (Real.exp_pos _).le)).trans_eq ?_
    have hcp := P.width.1
    have hx := P.small.1
    have hu : Real.exp (1/4*x*fourth S k X Y φ) * damp S k x X Y φ = 1 := by
      rw [damp,← Real.exp_add,show 1/4*x*fourth S k X Y φ + -(x/4)*fourth S k X Y φ = 0 by ring,
        Real.exp_zero]
    rw [show rad S x = S.c * x^(-(1/4):ℝ) from rfl]
    rw [show 1/4*x*fourth S k X Y φ = x*fourth S k X Y φ / 4 by ring] at hu
    field_simp
    linear_combination fee P.kap * reg (S.κ/2) X φ * hu
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((damp_le P.small.1 φ).trans
    (reg_one (half_pos P.kap).le X φ)) (by norm_num)) ht

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
