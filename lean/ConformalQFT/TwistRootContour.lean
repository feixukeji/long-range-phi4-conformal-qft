import ConformalQFT.TwistRootJet

/-! The two signs of the extraction contour on twisted lines. The
alternating sum is controlled by `Jn_alt_exp` with one variable for
each selected small support, as in `Volume.Contour`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN Extraction Polymer
open Volume (along reg reg_pos small shiftBlock diskRate shift_lin rate_bound)
noncomputable section
set_option maxHeartbeats 1300000
local instance (priority := high) rootContourEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {h κ R : ℝ}
    {v : Sm → Volume.Site a → ℂ} {F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ}
    {T : Finset (Finset (Volume.Site a))} {X : Finset (Volume.Site a)}

def Disk (h κ R : ℝ) (v : Sm → Volume.Site a → ℂ)
    (F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ) :=
  (∀ φ f i, ContDiff ℝ 9 (fun t : ℝ => v (φ+t • f) i)) ∧
  (∀ φ f W i, ContDiff ℝ 9 (fun t : ℝ => F (φ+t • f) W i)) ∧
  ∀ z : Finset (Volume.Site a) → ℂ, (∀ W ∈ small a, ‖z W‖ ≤ 2*R) →
    ∀ i, JetBd h κ {i} (fun φ => shiftBlock a v F z φ i) 4

lemma Disk.shift_bound (hd : Disk h κ R v F) {φ f : Sm} (hp : twistedField a φ)
    (hf : Direction h X f) (z : Finset (Volume.Site a) → ℂ) (hz : ∀ W ∈ small a, ‖z W‖ ≤ 2*R) :
    Jn 9 (fun t : ℝ => Extraction.wt (shiftBlock a v F z (φ+t • f)) X) 0 ≤
      4^X.card * reg κ X φ := by
  have hh (i) (hi : i ∈ X) := hd.2.2 z hz i φ hp f (hf.subset (singleton_subset_iff.mpr hi))
  refine (Jn_prod_le X (a := fun i t => shiftBlock a v F z (φ+t • f) i)
    (fun i hi => (hh i hi).1) 0).trans ?_
  rw [reg,← prod_const,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Jn_nonneg ..) fun i hi => ?_
  have hu := (hh i hi).2
  rw [reg,prod_singleton] at hu
  exact hu

theorem Disk.contour (hd : Disk h κ R v F) (hR : 1 < R) (ht : T ⊆ small a)
    (hx : X ⊆ U T) (hne : T.Nonempty)
    {b e : ℂ} (hb : ‖b‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    JetBd h κ X (fun ψ => Extraction.wt (shiftBlock a v F (fun _ => b) ψ) X *
      ∏ W ∈ T, (Complex.exp (e * ∑ i ∈ X.filter (· ∈ W), F ψ W i) - 1))
         (diskRate R ^ T.card) := by
  intro φ hp f hf
  let u := fun t : ℝ => ∑ i ∈ X, v (φ+t • f) i
  let s := fun (W : Finset (Volume.Site a)) (t : ℝ) => ∑ i ∈ X.filter (· ∈ W), F (φ+t • f) W i
  let E := fun W V : Finset (Volume.Site a) => if W = V then e else 0
  have hu : ContDiff ℝ 9 u := ContDiff.sum fun i _ => hd.1 φ f i
  have hs (W) : ContDiff ℝ 9 (s W) := ContDiff.sum fun i _ => hd.2.1 φ f W i
  have hz (z : Finset (Volume.Site a) → ℂ) (hz : ∀ W ∈ small a, ‖z W‖ ≤ 2*R) :
      Jn 9 (fun t => Complex.exp (Jet.lin (small a) u s z t)) 0 ≤ 4^X.card * reg κ X φ := by
    have hh := hd.shift_bound hp hf z hz
    simp_rw [shift_lin] at hh
    exact hh
  have he' (z : Finset (Volume.Site a) → ℂ) (hz : ∀ W, ‖z W‖ ≤ R) (W) (_ : W ∈ small a) :
      ‖Jet.par T (fun _ => b) E z W‖ ≤ 2*R := by
    unfold Jet.par E
    simp only [mul_ite,mul_zero,sum_ite_eq']
    by_cases hw : W ∈ T
    · rw [if_pos hw]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      linarith [mul_le_of_le_one_right (norm_nonneg (z W)) he,hz W]
    rw [if_neg hw,add_zero]; linarith
  have hsel (W) (hw : W ∈ T) (t) :
      ∑ V ∈ small a, E W V * s V t = e * s W t := by
    simp [E,ite_mul,ht hw]
  have hfun : along (fun ψ => Extraction.wt (shiftBlock a v F (fun _ => b) ψ) X *
      ∏ W ∈ T, (Complex.exp (e * ∑ i ∈ X.filter (· ∈ W), F ψ W i) - 1)) φ f =
      fun t => Complex.exp (Jet.lin (small a) u s (fun _ => b) t) *
        ∏ W ∈ T, (Complex.exp (∑ V ∈ small a, E W V * s V t) - 1) := by
    funext t
    rw [along,shift_lin]
    exact congrArg (_ * ·) (prod_congr rfl fun W hw => by rw [hsel W hw])
  rw [hfun]
  constructor
  · exact (lin_smooth hu (fun W _ => hs W) _).cexp.mul (contDiff_prod fun W _ =>
      (ContDiff.sum (fun V _ => contDiff_const.mul (hs V))).cexp.sub contDiff_const)
  have hc : X.card ≤ 8*T.card := (card_le_card hx).trans (by
    rw [mul_comm]
    exact card_biUnion_le_card_mul _ _ _ fun W hw => (mem_filter.mp (ht hw)).2.2)
  refine (Jn_alt_exp hu (fun W _ => hs W) T (fun _ => b) E hR hz he').trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (rate_bound hR (card_pos.mpr hne) hc) (reg_pos ..).le)
  ring

end
end ConformalQFT.Lattice.Mesh.Quotient
