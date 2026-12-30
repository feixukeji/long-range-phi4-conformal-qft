import ConformalPhi4.BMSEnergyCost

/-! 体流、正则场参数、插入数据与定理 F 的入口。 -/
open Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Step ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt
noncomputable section

attribute [local irreducible] Dg
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

structure Weights where
  M₁ : ℝ
  M : ℝ
  ratio : ℝ
  τ : ℝ
  Cp : ℝ

structure Ready (B : Thresholds P) (w : Weights) (e : ℝ) : Prop where
  unit : P.A*e ≤ 1
  vacuum : P.coeff*e ≤ Real.log 2
  small : B.SmallCost e
  rad : 2 < P.radius e
  tree : SmallI2 P.L (P.bulkCoeff * e ^ (1/2:ℝ)) (2 ^ Dg P.L)
    (P.bulkCoeff * e ^ (1/4:ℝ)) (Bulk.ρR (P.radius e)) w.M₁ w.M (e^(1/5:ℝ)) (e^(1/8:ℝ))
  terminal : Bulk.SmallEnd P.L B.C₁ w.M₁ (e^(1/8:ℝ)) w.ratio
  insert : Bulk.SmallIns P.L (P.radius e) P.lam P.T w.M₁ (e^(1/8:ℝ))
    (1/2) w.Cp w.τ (32 * e^(1/8:ℝ)/(1/2))

theorem Thresholds.weights (B : Thresholds P) : ∃ w : Weights, ∀ᶠ e in 𝓝[>] 0, Ready B w e := by
  obtain ⟨M₁,M,d,τ,Cp,e₀,h₀,h⟩ := exists_params' P.L P.bulkCoeff P.extCoeff B.C₁ P.T P.lam
    (1/2) P.bulkCoeff_pos.le P.ext_pos B.C₁_ge (by norm_num) (by norm_num) P.ins
  refine ⟨⟨M₁,M,d,τ,Cp⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds h₀),
    B.eventually_cost, P.eventually_vacuum, ev_pow P.A 1 one_pos] with e he hle hc hv hu
  obtain ⟨hr,ht,hs,_,hi⟩ := h e he hle
  rw [Real.rpow_one] at hu
  exact ⟨hu,hv.1,hc,hr,ht,hs,hi⟩

namespace Ready

variable {B : Thresholds P} {w : Weights} (h : Ready B w e) (O : Orbit P e)
include h

def volumeData : VB (B.data O.S) where
  P := O.S.par
  dφ := O.S.M.delta.symm
  B := O.bulk
  hN := rfl
  fl := O.isFlow
  κ₀ := P.bulkCoeff * e^(1/2:ℝ)
  cP := P.bulkCoeff * e^(1/4:ℝ)
  R := P.radius e
  M₁ := w.M₁
  Mm := w.M
  aa := e^(1/5:ℝ)
  β := e^(1/8:ℝ)
  C₁ := B.C₁
  ρρ := w.ratio
  est := O.est h.unit
  R2 := h.rad
  sm := h.tree
  se := h.terminal
  g₀ := O.S.gbar/2
  A₀ := P.coeff*e
  g0 := half_pos O.S.pos
  gk := O.gk
  μk := O.μk
  ck := O.ck
  good := O.good
  Veq _ _ := rfl
  V0 := O.V
  V0n x := O.nice_fineV _ x
  V00 _ _ _ := rfl
  cV := (P.coeff*e)^2/(2*(O.S.gbar/2)) + P.coeff*e
  cV0 := add_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (half_pos O.S.pos).le))
    (O.good 0).A_nonneg
  V0lo x φ := by
    have ht := V_lo (P := O.S.par) P.odd (half_pos O.S.pos) (O.good x.lev) x φ
    have hn := mul_nonneg (half_pos (half_pos O.S.pos)).le
      (en_nonneg (Δ := O.S.par.dφ) (L := P.L) φ x)
    exact le_trans (by linarith only [hn]) ht
  σN := le_rfl

def insertion : InsD (h.volumeData O) where
  lam := P.lam
  K₀ := P.T
  θ := 1/2
  Cp := w.Cp
  τ := w.τ
  ν := 32 * e^(1/8:ℝ)/(1/2)
  estT := O.estT h.unit h.vacuum
  si := h.insert

theorem regular : SM (h.volumeData O) where
  N1 := by change 1 ≤ (6:ℕ); decide
  hAm := B.hAm O.S
  hC := B.hC O.S
  hκ := B.hκ O.S h.small _ rfl rfl rfl
  hD := ⟨0,fun _ hd => False.elim (Finset.notMem_empty _ hd)⟩

theorem bare {a : ℝ} (ha : 0 < a) :
    Bare (h.volumeData O) ρ N.ℓ ha
      (a ^ (-(3-4*scalingDimension e)) * O.g) (a ^ (-(3-2*scalingDimension e)) * O.m) := by
  have hd := O.S.M.delta
  constructor
  · change O.gk 0 = _ * (a*N.ℓ) ^ (3-4*O.S.D.Δ)
    rw [O.init_g,hd,bare_scale_cancel ha N.length,show 3-4*scalingDimension e = e by
      unfold scalingDimension; ring]
  · change O.μk 0 = _ * (a*N.ℓ) ^ (3-2*O.S.D.Δ)
    rw [O.init_m,hd,bare_scale_cancel ha N.length,show 3-2*scalingDimension e = (3+e)/2 by
      unfold scalingDimension; ring]
  · exact (congrFun (O.norm.wick 0) 0).trans
      (noiseCovariance_zero_wick P.L ha N.length O.S.M.moll O.S.M.rad O.S.M.nrm)

theorem hasData {a : ℝ} (ha : 0 < a) :
    HasTheoremFData (scalingDimension e) ρ ha
      (a ^ (-(3-4*scalingDimension e)) * O.g) (a ^ (-(3-2*scalingDimension e)) * O.m) := by
  obtain ⟨η,mw,hw⟩ := exists_SMw (h.volumeData O)
  have hΔ : HΔ (B.data O.S) :=
    ⟨O.S.M.rad, show 4 * O.S.D.Δ ≤ 3 from by linarith [O.S.delta_bounds.2]⟩
  exact ⟨B.data O.S,h.volumeData O,η,mw,N.ℓ,O.S.M.delta,hΔ,h.regular O,hw,
    (by change 2 ≤ (6:ℕ); decide),⟨h.insertion O⟩,O.S.M.moll,N.length,O.S.M.nrm,h.bare O ha⟩

end Ready
end
end ConformalPhi4.BMS
