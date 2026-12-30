/-
参数固定、区域变大的一族模型：全部常数与区域无关。
-/
import ConformalPhi4.ThFE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 区域的数据：最粗的水平 `J`、区域的大小 `ρ₀`、块与胞腔的范围、最粗的场的截断。 -/
structure Gm (s : SD) where
  J : ℕ
  ρ₀ : ℤ
  M : ℕ
  Mc : ℕ
  hM : ρ₀ ≤ M
  hMc : M + 1 ≤ Mc
  K : CD.Cof
  Rg : ℝ
  hT : K.T = (s.L : ℝ) ^ (J + 1)
  hχ : ∀ x : E3, ‖x‖ < Rg → (K.χ : E3 → ℝ) x = 1
  cov : Rg + (s.L : ℝ) ^ (J + 1) + 2 ≤ Mc

/-- 换掉区域。 -/
def Gm.sd {s : SD} (g : Gm s) : SD := { s with J := g.J, ρ₀ := g.ρ₀, M := g.M, Mc := g.Mc, Ds := ∅, hM := g.hM, hMc := g.hMc }

/-- 相应的模型。 -/
def Gm.md {s : SD} (g : Gm s) : Md := ⟨g.sd, g.K, g.Rg, g.hT, g.hχ, g.cov⟩

/-- 单位块上的势能：在 `2|x| ≤ ρ₀` 处是体的，别处只要求下界 `-cV`，`cV` 可以与 `v` 的不同。 -/
structure V0d {s : SD} (v : VB s) (g : Gm s) where
  V0 : Blk → Sm → ℝ
  V0n : ∀ x, (fld v.P s.L s.odd).Nice {x} (V0 x)
  V00 : ∀ x : Blk, x.lev = 0 → (∀ k, 2 * |x.pos k| ≤ g.ρ₀) → V0 x = v.B.V x
  /-- 势能的下界，可以依赖截断函数 -/
  cV : ℝ
  cV0 : 0 ≤ cV
  V0lo : ∀ x φ, -cV ≤ V0 x φ

/-- 相应的流的数据。 -/
def V0d.vb {s : SD} {v : VB s} {g : Gm s} (w : V0d v g) : VB g.md.s where
  P := v.P
  dφ := v.dφ
  B := v.B
  hN := v.hN
  fl := v.fl
  κ₀ := v.κ₀
  cP := v.cP
  R := v.R
  M₁ := v.M₁
  Mm := v.Mm
  aa := v.aa
  β := v.β
  C₁ := v.C₁
  ρρ := v.ρρ
  est := v.est
  R2 := v.R2
  sm := v.sm
  se := v.se
  g₀ := v.g₀
  A₀ := v.A₀
  g0 := v.g0
  gk := v.gk
  μk := v.μk
  ck := v.ck
  good := v.good
  Veq := v.Veq
  V0 := w.V0
  V0n := w.V0n
  V00 := w.V00
  cV := w.cV
  cV0 := w.cV0
  V0lo := w.V0lo
  σN := v.σN

section

variable {s : SD} {v : VB s} {g g' : Gm s} (w : V0d v g) (w' : V0d v g')

lemma re_cg : cg 0 (K0 g.md.s) = cg 0 (K0 s) := by
  have a1 : ∀ (s : SD) (b : Sm) (K : SD.Cut s), (SD.cpt K b).Hg = 216 * n1 s.D.ρ / s.D.ig := fun _ _ _ => rfl
  have a2 : ∀ (s : SD) (b : Sm) (K : SD.Cut s), (SD.cpt K b).HQ (SD.Ce s.N) = 576 * n1 s.D.ρ * SD.Ce s.N * (s.L : ℝ) ^ 2 / s.D.ig := fun _ _ _ => rfl
  have a3 : ∀ (s : SD) (b : Sm), (s.alg b).L = s.L := fun _ _ => rfl
  rw [cg, cg, CGg, CGg, a1, a1, a2, a2, a3, a3]; rfl

lemma re_θ : θv w.vb = θv v := by
  have h : Ca w.vb = Ca v := by unfold Ca; rw [re_cg]; rfl
  unfold θv; rw [h]

lemma re_Nθ (mw : ℕ) : Nθ w.vb mw = Nθ v mw := by unfold Nθ; rw [re_θ]; rfl

lemma re_Θ : Θv w.vb = Θv v := by unfold Θv; rw [re_θ]

lemma re_Kv (mw : ℕ) : Md.Kv w.vb mw = Md.Kv v mw := by unfold Md.Kv; rw [re_Nθ, re_Θ, re_cg]; rfl

lemma re_SM (S : SM v) : SM w.vb where
  N1 := S.N1
  hAm := S.hAm
  hC := S.hC
  hκ := by
    have h := S.hκ
    have e : κκ w.vb = κκ v := by unfold κκ kq; rw [re_cg]; rfl
    rw [e]; exact h
  hD := ⟨0, fun d hd => absurd hd (Finset.notMem_empty d)⟩

lemma re_SMw {η : ℝ} {mw : ℕ} (M : SMw v η mw) : SMw w.vb η mw := ⟨M.m1, M.s1, M.η0, M.h⟩

lemma re_HΔ (h : HΔ s) (g : Gm s) : HΔ g.md.s := ⟨h.rad, h.Δ34⟩

variable (mw : ℕ) (h : HΔ s)

lemma re_κu : Md.κu w.vb mw (re_HΔ h g) = Md.κu w'.vb mw (re_HΔ h g') := by unfold Md.κu; rw [re_Kv, re_Kv]; rfl

lemma re_k1 : Md.k1' w.vb mw = Md.k1' w'.vb mw := by unfold Md.k1'; rw [re_Kv, re_Kv]

lemma re_k2 : Md.k2' w.vb mw (re_HΔ h g) = Md.k2' w'.vb mw (re_HΔ h g') := by unfold Md.k2'; rw [re_κu w w' mw h, re_k1 w w']; rfl

lemma re_k3 : Md.k3' w.vb mw (re_HΔ h g) = Md.k3' w'.vb mw (re_HΔ h g') := by unfold Md.k3'; rw [re_k2 w w' mw h]; rfl

lemma re_k4 : Md.k4' w.vb mw (re_HΔ h g) = Md.k4' w'.vb mw (re_HΔ h g') := by unfold Md.k4'; rw [re_k1 w w', re_k3 w w' mw h, re_Kv, re_Kv]

lemma re_k6 (n : ℕ) : Md.k6' w.vb mw (re_HΔ h g) n = Md.k6' w'.vb mw (re_HΔ h g') n := by unfold Md.k6'; rw [re_k4 w w' mw h]; rfl

lemma re_k7 : Md.k7' w.vb mw (re_HΔ h g) = Md.k7' w'.vb mw (re_HΔ h g') := by unfold Md.k7'; rw [re_k2 w w' mw h, re_k3 w w' mw h]; rfl

lemma re_Ks : Md.Ks w.vb mw (re_HΔ h g) = Md.Ks w'.vb mw (re_HΔ h g') := by unfold Md.Ks; have e := re_k6 w w' mw h (g.md.s.N + 5); rw [re_k7 w w' mw h, e]; rfl

end

end FC

end Flow

end ConformalPhi4
