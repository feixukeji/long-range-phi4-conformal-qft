import ConformalPhi4.Volume.TorusJet
import ConformalPhi4.JetAlt

/-! The contour bound for a selected family of small supports, in both
signs. Each auxiliary complex variable belongs to one support. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC DCutoff JetN Extraction Polymer Classical

local instance (priority := high) contourEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {h κ R : ℝ}

def diskRate (R : ℝ) := 10*4^8*(2/R)

def shiftBlock (a : ℕ) [NeZero a] (v : Sm → Site a → ℂ)
    (F : Sm → Finset (Site a) → Site a → ℂ) (z : Finset (Site a) → ℂ) (φ : Sm) (i : Site a) :=
  Complex.exp (v φ i + ∑ W ∈ (small a).filter (fun W => i ∈ W), z W * F φ W i)

structure Disk (h κ R : ℝ) (v : Sm → Site a → ℂ)
    (F : Sm → Finset (Site a) → Site a → ℂ) : Prop where
  base : ∀ φ ∈ periodicSet a, ∀ f ∈ periodicSet a, ∀ i,
    ContDiff ℝ 9 (fun t : ℝ => v (φ+t • f) i)
  shift : ∀ φ ∈ periodicSet a, ∀ f ∈ periodicSet a, ∀ W i,
    ContDiff ℝ 9 (fun t : ℝ => F (φ+t • f) W i)
  stable : ∀ z : Finset (Site a) → ℂ, (∀ W ∈ small a, ‖z W‖ ≤ 2*R) →
    ∀ i, JetBd h κ {i} (fun φ => shiftBlock a v F z φ i) 4

variable {v : Sm → Site a → ℂ} {F : Sm → Finset (Site a) → Site a → ℂ}
  {T : Finset (Finset (Site a))} {X : Finset (Site a)}

lemma shift_lin (X : Finset (Site a)) (v : Sm → Site a → ℂ)
    (F : Sm → Finset (Site a) → Site a → ℂ) (z : Finset (Site a) → ℂ)
    (φ f : Sm) (t : ℝ) :
    Extraction.wt (shiftBlock a v F z (φ+t • f)) X =
      Complex.exp (Jet.lin (small a) (fun r => ∑ i ∈ X, v (φ+r • f) i)
        (fun W r => ∑ i ∈ X.filter (· ∈ W), F (φ+r • f) W i) z t) := by
  unfold Extraction.wt shiftBlock Jet.lin
  rw [← Complex.exp_sum,sum_add_distrib]
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := X) (t := small a)]

lemma shift_bound (hd : Disk h κ R v F) {φ f : Sm} (hp : φ ∈ periodicSet a)
    (hf : Direction h X f) (z : Finset (Site a) → ℂ) (hz : ∀ W ∈ small a, ‖z W‖ ≤ 2*R) :
    Jn 9 (fun t : ℝ => Extraction.wt (shiftBlock a v F z (φ+t • f)) X) 0 ≤
      4^X.card * reg κ X φ := by
  have hh (i) (hi : i ∈ X) := hd.stable z hz i φ hp f (hf.subset (singleton_subset_iff.mpr hi))
  refine (Jn_prod_le X (a := fun i t => shiftBlock a v F z (φ+t • f) i)
    (fun i hi => (hh i hi).1) 0).trans ?_
  rw [reg,← prod_const,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Jn_nonneg ..) fun i hi => ?_
  have hu := (hh i hi).2
  rw [reg,prod_singleton] at hu
  exact hu

lemma rate_bound (hR : 1 < R) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 8*n) :
    10 * 4 ^ m * (2/R) ^ n ≤ diskRate R ^ n := by
  rw [diskRate,mul_pow,mul_pow,← pow_mul]
  have hp : 0 < R := by linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) (pow_le_pow_right₀ (by norm_num) hm)
      (by positivity) (by positivity)) (by positivity)

theorem Disk.contour (hd : Disk h κ R v F) (hR : 1 < R) (ht : T ⊆ small a)
    (hx : X ⊆ U T) (hne : T.Nonempty)
    {b e : ℂ} (hb : ‖b‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    JetBd h κ X (fun ψ => Extraction.wt (shiftBlock a v F (fun _ => b) ψ) X *
      ∏ W ∈ T, (Complex.exp (e * ∑ i ∈ X.filter (· ∈ W), F ψ W i) - 1))
        (diskRate R ^ T.card) := by
  intro φ hp f hf
  let u := fun t : ℝ => ∑ i ∈ X, v (φ+t • f) i
  let s := fun (W : Finset (Site a)) (t : ℝ) => ∑ i ∈ X.filter (· ∈ W), F (φ+t • f) W i
  let E := fun W V : Finset (Site a) => if W = V then e else 0
  have hu : ContDiff ℝ 9 u := ContDiff.sum fun i _ => hd.base φ hp f hf.1 i
  have hs (W) : ContDiff ℝ 9 (s W) := ContDiff.sum fun i _ => hd.shift φ hp f hf.1 W i
  have hz (z : Finset (Site a) → ℂ) (hz : ∀ W ∈ small a, ‖z W‖ ≤ 2*R) :
      Jn 9 (fun t => Complex.exp (Jet.lin (small a) u s z t)) 0 ≤ 4^X.card * reg κ X φ := by
    have hh := shift_bound hd hp hf z hz
    simp_rw [shift_lin] at hh
    exact hh
  have he' (z : Finset (Site a) → ℂ) (hz : ∀ W, ‖z W‖ ≤ R) (W) (_ : W ∈ small a) :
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
end ConformalPhi4.Volume
