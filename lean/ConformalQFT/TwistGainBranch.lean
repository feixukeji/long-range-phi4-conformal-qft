import ConformalQFT.TwistGainAbsorb
import ConformalQFT.TwistGainAverage

/-! Bound a rescaled activity times the unoccupied weight. A singleton
has no gain in the cardinality weight, so it uses the line estimate and
the surviving quartic term. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (reg along children down)
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
attribute [local instance high] siteEq
attribute [local irreducible] System.run Shell.covariance

variable {a : ℕ} [NeZero a] {S : System} [NeZero S.L] {A x g m w : ℝ} {k : ℕ}
    {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*S.L))} {u : Sm → ℂ}
    {hA : 1 ≤ A} (P : Params hA S x g m k)

def branch (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (X : Finset (Volume.Site a))
    (Y : Finset (Volume.Site (a*S.L))) (u : Sm → ℂ) (φ : Sm) :=
  u (down S.L S.ε φ) * freePart S g m k X Y φ

private lemma small_arithmetic {r q b D R B T : ℝ}
    (hr : 0 < r) (hw : 0 ≤ w) (hD : 0 < D) (hd : D ≤ 1)
    (hR : 1 ≤ R) (hb : 0 ≤ b) (hb' : b ≤ R)
    (ht : (5+q)*D ≤ B*R) (hT : r*B ≤ 1/256)
    (h : T ≤ w/512) :
    (r*(5+q)*(8*w*b) + T) * (2*D) ≤ w/8*(R*R) := by
  have h₁ : r*((5+q)*D) ≤ (1/256)*R :=
    (mul_le_mul_of_nonneg_left ht hr.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hT (by linarith))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ w*b by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb' (mul_nonneg hw (zero_le_one.trans hR))
  have h₄ := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hR hR) hw
  have h₅ := mul_le_mul_of_nonneg_right hd hw
  linarith only [h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_right h hD.le,hw]

include P
variable (hc : 4*(S.L:ℝ)^(1-2*scalingDimension S.ε) ≤ 1/2)
    (hr : 2*rate S ≤ 1)
    (hy : Y ⊆ children S.L X)
    (hw : 0 ≤ w) (hu : NineBound (rad S x) (4*S.κ) Y u (8^Y.card*w))
include hc hr hy hw hu

lemma single (hl : 3 ≤ S.L) (ht : rate S*(5 + fee P.kap / S.c) ≤ 1/256)
    (hX : X = {0}) (hY : Y.card = 1) (hzero : ‖u 0‖ ≤ w/512) :
    NineBound (2*rad S x) S.κ X (branch S g m k X Y u) (w/8) := by
  intro φ hp f hf
  have df := Dir.downward S.odd (show Dir (2*rad S x) X f from hf) hy S.ε
  change Dir (rate S * (2*rad S x)) _ _ at df
  rw [mul_left_comm,← mul_assoc] at df
  have dp := Dir.downward S.odd (dir_size X hp) hy S.ε
  have hU := hu
  rw [hY,pow_one] at hU
  obtain ⟨hs,hJ⟩ := directional P.pos (by linarith [P.kap]) (by positivity) hU
    (rate_pos S) hr (size_nn ..) dp df
  obtain ⟨hd,he⟩ := free_jet P hy hp hf
  rw [hX,Finset.card_singleton,pow_one] at he
  rw [← hX] at he
  have hline : along (branch S g m k X Y u) φ f = fun t =>
      along u (down S.L S.ε φ) (down S.L S.ε f) t * along (freePart S g m k X Y) φ f t :=
    funext fun t => by simp only [along,branch,Volume.down_line]
  rw [hline]
  refine ⟨hs.mul hd,(Jn_mul_le hs hd 0).trans ((mul_le_mul hJ he (Jn_nonneg ..)
    ((Jn_nonneg ..).trans hJ)).trans ?_)⟩
  rw [← reg_half S.κ X φ]
  exact small_arithmetic (rate_pos S) hw
    (Real.exp_pos _) (damp_le P.small.1 φ) (reg_one (half_pos P.kap).le _ _)
    (Volume.reg_pos ..).le (reg_down S.odd P.kap hc hp hy)
    (absorb P hl hX hY φ) ht hzero

lemma ordinary (hcard : X.card ≤ Y.card) :
    NineBound (2*rad S x) S.κ X (branch S g m k X Y u) (16^Y.card*w) := by
  intro φ hp f hf
  have df := Dir.downward S.odd (show Dir (2*rad S x) X f from hf) hy S.ε
  have hle : rate S * (2*rad S x) ≤ rad S x := by
    rw [mul_left_comm,← mul_assoc]
    exact mul_le_of_le_one_left P.pos.le hr
  obtain ⟨hs,hJ⟩ := hu _ (down_twisted S.odd.pos S.ε hp) (down S.L S.ε f)
    ⟨df.1,fun y h => (df.2 y h).trans hle⟩
  obtain ⟨hd,he⟩ := free_jet P hy hp hf
  have hF := he.trans ((mul_le_of_le_one_right (by positivity)
    (damp_le (S := S) (X := X) (Y := Y) (k := k) P.small.1 φ)).trans
    (pow_le_pow_right₀ one_le_two hcard))
  have hline : along (branch S g m k X Y u) φ f = fun t =>
      along u (down S.L S.ε φ) (down S.L S.ε f) t * along (freePart S g m k X Y) φ f t :=
    funext fun t => by simp only [along,branch,Volume.down_line]
  rw [hline]
  have hR := (reg_down S.odd P.kap hc hp hy).trans
    (reg_enlarge (show S.κ/2 ≤ S.κ by linarith [P.kap]) _ _)
  refine ⟨hs.mul hd,(Jn_mul_le hs hd 0).trans ((mul_le_mul
    (hJ.trans (mul_le_mul_of_nonneg_left hR (by positivity))) hF
    (Jn_nonneg ..) (mul_nonneg (by positivity) (Volume.reg_pos ..).le)).trans_eq ?_)⟩
  rw [show (16:ℝ) = 8*2 by norm_num,mul_pow]
  ring

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
