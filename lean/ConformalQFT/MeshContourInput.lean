import ConformalQFT.MeshContourGlobal
import ConformalQFT.MeshContourR
import ConformalQFT.MeshContourWidth
import ConformalQFT.MeshRegular

/-! The two polymer norms on the interpolation path. The comparison
coupling is independent of epsilon; its only appearance in a condition
on the derivative radii is through the finite-order Taylor ratio. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.StepReg
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 5000000
set_option Elab.async false
set_option maxRecDepth 5000
attribute [local irreducible] QEstimate.count

variable {σ n L M : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
  {ε h r κ κ' α c b A B d η : ℝ} {u : Input σ hσ} {C : Site → ℝ} {z : ℂ} {star : Bool}

def inputSum (star : Bool) (n M L : ℕ) (h κ α : ℝ) (C : Site → ℝ) (b : ℝ)
    (u : Input σ hσ) (z : ℂ) :=
  polymerNorm L 0 0 (fun X => BMS.Order.Fluct.size star n h κ α (doubleActivity M L C b u z X)) +
    ⨆ x : {x : Blk // x.lev = 0}, BMS.Order.Fluct.size star n h κ α
      (Mesh.single (hσ := hσ) (x := x.val) M u.g u.m (C 0) b z)

lemma double_eq (M L : ℕ) (C : Site → ℝ) (b : ℝ) (u : Input σ hσ) (z : ℂ) (X : Finset Blk) :
    doubleActivity M L C b u z X = fun ζ ψ =>
      quad M L u.g u.m C u.w (C 0) b z ζ ψ + z^3 * u.R X (ζ+ψ) := by
  funext ζ ψ
  unfold doubleActivity quad Input.activity Q.weighted
  ring

lemma quad_reg (hM : Odd M) (hs : 4 ≤ σ) (hl : 0 < L) (hB : 1 ≤ B)
    (hw : KernelBound M B u.w) (hc : Mesh.CovBound M B C) (z : ℂ) (b : ℝ)
    (ζ : BMS.Field σ hσ X) :
    Reg n (quad M L u.g u.m C u.w (C 0) b z ζ) := by
  have hq : Reg n (meshQ (hσ := hσ) (X := X) M L 0 u.g C u.w) :=
    Q.activity n hM hl 0 (trace_bound_uniform hs) hB hw hc u.g
  have hv (w : ℝ) := (Mesh.potential_reg n (X := X) (hσ := hσ) hM hs ∅ u.g u.m w).neg.exp
  exact ((Reg.const _).mul ((hq.shift ζ).mul (hv _))).add
    ((Reg.const _).mul ((hq.shift ζ).mul (((hv _).shift ζ).sub (hv _))))

lemma split_bound (hM : Odd M) (hs : 4 ≤ σ) (hl : 0 < L) (hB : 1 ≤ B)
    (hw : KernelBound M B u.w) (hc : Mesh.CovBound M B C)
    (hreg : ∀ X, IsPoly L 0 X → Reg n (u.R X)) (hh : 0 < h) :
    polymerNorm L 0 0 (fun X => BMS.Order.Fluct.size star n h κ α (doubleActivity M L C b u z X)) ≤
      polymerNorm L 0 0 (fun X => BMS.Order.Fluct.size star n h κ α
        (quad (hσ := hσ) (X := X) M L u.g u.m C u.w (C 0) b z)) +
      ENNReal.ofReal (‖z‖^3) * polymerNorm L 0 0 (fun X => BMS.Order.Fluct.size star n h κ α
        (fun ζ φ => u.R X (ζ+φ))) := by
  rw [← polymerNorm_mul]
  refine le_trans (polymerNorm_mono_poly ?_) (polymerNorm_add_le ..)
  intro Y hy
  rw [double_eq,Pi.add_apply]
  exact size_add (star := star) (z := z)
    (F := quad (hσ := hσ) (X := Y) M L u.g u.m C u.w (C 0) b z)
    (U := fun ζ φ => u.R Y (ζ+φ))
    (fun ζ => (quad_reg (n := n) hM hs hl hB hw hc z b ζ).smooth)
    (fun ζ => ((hreg Y hy).shift ζ).smooth) hh

private lemma numeric {q p T : ℝ} (hq : 0 < q) (hp : 0 < p) (hu : 0 < T)
    (hd : 0 < d) (hfit : Fits star d η z r) :
    ENNReal.ofReal (q*powers r) + ENNReal.ofReal (‖z‖^3) * ENNReal.ofReal (T*d^degree star η) +
      ENNReal.ofReal (p*powers r) ≤ ENNReal.ofReal ((q+T+p)*powers r) := by
  have hw' := powers_pos hfit.pos
  have hr₀ := hfit.pos
  have h₃ := hfit.cube.trans (show r^3 ≤ powers r from le_add_of_nonneg_left (by positivity))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left h₃ hu.le])

theorem input_bound (hn : 1 ≤ n) (hs : 4 ≤ σ) (hl : 1 ≤ L) (hB : 1 ≤ B)
    (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Ioc 0 κ) :
    ∃ D > (0:ℝ), ∀ {M : ℕ}, Odd M → ∀ {ε d c η : ℝ}, ε ∈ Ioc (0:ℝ) 1 →
      d ∈ Ioc (0:ℝ) 1 → 0 < c → c ≤ BMS.Order.Stability.cap n B →
      d*(L:ℝ)^4 ≤ BMS.Order.Stability.cap n B ^ 4 →
      (referenceRadius L ε / activityRadius c d)^n ≤ d^2 →
    ∀ {C : Site → ℝ} {b : ℝ} (u : Input σ hσ),
      Couplings B A d (C 0) b u.g u.m → KernelBound M B u.w → Mesh.CovBound M B C →
      (∀ X, IsPoly L 0 X → Reg n (u.R X)) →
      BMS.Order.globalFieldNorm n L 0 0 (activityRadius c d) κ u.R ≤ ENNReal.ofReal (A*d^(3/4-η)) →
      BMS.Order.globalZeroNorm n L 0 0 (referenceRadius L ε) u.R ≤ ENNReal.ofReal (A*d^(11/4-η)) →
    ∀ {star z r}, Fits star d η z r →
      Contour.inputSum star n M L (width star L ε c d) κ (fluctuationStrength L ε κ') C b u z ≤
        ENNReal.ofReal (D * powers r) := by
  obtain ⟨K,hK,h₆⟩ := Contour.sixth_exists hs hk
  obtain ⟨J,hJ,hj⟩ := regCost_exists hs hl hk hk'
  obtain ⟨T,hT,ht⟩ := remainder_bound n σ hs hk hk'
  let q := QEstimate.total L 0 (meshFee n B K * J)
  let p := pFee n B A * J
  let u₀ := A+T*(2*A)
  have hq : 0 < q := mul_pos (mul_pos
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) (QEstimate.cap_pos hl 0))
    (mul_pos (meshFee_pos n hB hK) hJ)
  have hp : 0 < p := mul_pos (pFee_pos n hB ha) hJ
  have hu : 0 < u₀ := by unfold u₀; positivity
  refine ⟨q+u₀+p,add_pos (add_pos hq hu) hp,?_⟩
  intro M hM ε d c η he hd hc hh hd' hr C b u hgm hw hC hreg hf hz star z r hfit
  have hwid := widths hB hc hl hd he hh hd' star
  have Hq := quad_bound (D := C) hM hs hl he hk hJ hj hK (hσ := hσ) h₆ star hwid.1 hwid.2 hgm hw hC
    hfit.pos hfit.first
  have Hp := single_bound hM hn hs ha hl he hk hJ hj (hσ := hσ) star hwid.1 hwid.2 hgm
    hfit.pos hfit.first
  have Hr := ht hl he.1 hd.1 hc ha hr u hreg hf hz star
  unfold Contour.inputSum
  refine le_trans ?_ (numeric hq hp hu hd.1 hfit)
  refine add_le_add ?_ (iSup_le fun l => Hp l.val)
  refine (split_bound (b := b) (z := z) (star := star) (u := u)
    hM hs hl hB hw hC hreg hwid.1.hp).trans ?_
  exact add_le_add Hq (mul_le_mul_of_nonneg_left Hr zero_le)

end
end ConformalQFT.Lattice.Mesh.Contour
