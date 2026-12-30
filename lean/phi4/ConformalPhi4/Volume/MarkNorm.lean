import ConformalPhi4.Volume.MarkBudget

/-! Uniform bounds at the original weight. The same numerical function
can dominate all four evaluations of the marked polynomial. -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m b c t : ℝ} {A : D.Dynamics P ε}

def NormBound (A : D.Dynamics P ε) (κ : ℝ) (K : Activities a) (C : ℝ) :=
  Local K ∧ Supported K ∧ ∃ k : Pol a ℝ, Supported k ∧ RootBound ((P.L:ℝ)^5) k C ∧
    ∀ X, JetBd A.S.rg.h κ X (K X) (k X)

lemma NormBound.controlled {κ : ℝ} {K : Activities a} (h : NormBound A κ K b) : Controlled κ K := by
  obtain ⟨hl,_,k,_,hb,hk⟩ := h
  exact ⟨hl,fun X => (hk X).growth (h_pos A).le (hb.nonneg _)⟩

lemma NormBound.double {K : Activities a} (h : NormBound A P.κ K b) :
    NormBound A (2*P.κ) K b := by
  obtain ⟨hl,hs,k,ht,hb,hk⟩ := h
  exact ⟨hl,hs,k,ht,hb,fun X => (hk X).enlarge (hb.nonneg _) (by linarith [P.κp])⟩

lemma NormBound.roots {κ : ℝ} {K : Activities a} (h : NormBound A κ K b)
    (ht : A.S.rg.t ≤ A.S.rg.h) :
    RootBound ((P.L:ℝ)^5) (jetCost A.S.rg.h κ K) b ∧
      RootBound ((P.L:ℝ)^5) (fun X => (zeroCost A.S.rg.t X (K X)).toReal) b := by
  obtain ⟨_,_,k,_,hb,hk⟩ := h
  have hs (X) := (hk X).cost
  constructor
  · refine hb.replace (by positivity) (fun _ => ENNReal.toReal_nonneg) (fun X => ?_) le_rfl
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs X)).trans_eq
      (ENNReal.toReal_ofReal (hb.nonneg X))
  refine hb.replace (by positivity) (fun _ => ENNReal.toReal_nonneg) (fun X => ?_) le_rfl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((zeroCost_le ht X _ κ).trans (hs X))).trans_eq (ENNReal.toReal_ofReal (hb.nonneg X))

lemma RootBound.discount {k : Pol a ℝ} (hk : RootBound ((P.L:ℝ)^5) k b)
    (ht : 1 ≤ t) (hc : 0 ≤ c) (he : c*b ≤ threshold P / 3 * t) :
    RootBound ((P.L:ℝ)^5) (Volume.discount t (fun Y => c * k Y)) (threshold P / 3) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨fun Y => div_nonneg (mul_nonneg hc (hk.nonneg _)) hp.le,fun i => ?_⟩
  unfold rootSum Volume.discount
  simp only [← mul_div_assoc,← sum_div,mul_left_comm _ c,← mul_sum]
  exact (div_le_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left (hk.bound i) hc).trans he)

def markFactor (P : Plan N) (q b c : ℝ) :=
  max 1 (max ((q*b)/(threshold P/3)) (c/(threshold P/3)))

def markBound (P : Plan N) (q b c : ℝ) :=
  4 * ((markFactor P q b c * markFactor P q b c) * (1/27))

lemma markFactor_one (P : Plan N) (q b c : ℝ) : 1 ≤ markFactor P q b c := le_max_left _ _

lemma markFactor_le (P : Plan N) (q b c : ℝ) :
    q*b ≤ threshold P/3 * markFactor P q b c ∧ c ≤ threshold P/3 * markFactor P q b c := by
  rw [mul_comm (threshold P/3)]
  have hp := div_pos (threshold_pos P) (by norm_num : (0:ℝ) < 3)
  exact ⟨(div_le_iff₀ hp).mp ((le_max_left _ _).trans (le_max_right _ _)),
    (div_le_iff₀ hp).mp ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma JetBd.add {a : ℕ} {h κ : ℝ} {X : Finset (Site a)} {u v : Sm → ℂ}
    (hu : JetBd h κ X u b) (hv : JetBd h κ X v c) : JetBd h κ X (fun φ => u φ + v φ) (b+c) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  obtain ⟨hd',hj'⟩ := hv φ hp f hf
  exact ⟨hd.add hd',(Jn_add_le hd hd' 0).trans (by rw [add_mul]; exact add_le_add hj hj')⟩

lemma mark_dominated {w : Activities a} {k : Pol a ℝ}
    (hl : Local w) (hs : Supported w) (ht : 1 ≤ t)
    (hk : RootBound ((P.L:ℝ)^5) k (1/27)) {x y : Site a}
    (he : ∀ X, JetBd A.S.rg.h P.κ X (w X) (4 * (twoCost x y t X * k X))) :
    NormBound A P.κ w (4 * ((t*t)*(1/27))) := by
  refine ⟨hl,hs,_,jetCost_supported hs A.S.rg.h P.κ,?_,fun X => (he X).sharpen⟩
  have ht' := zero_le_one.trans ht
  refine ⟨fun _ => ENNReal.toReal_nonneg,fun i => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hk.bound i) (mul_nonneg ht' ht')) (by norm_num : (0:ℝ) ≤ 4))
  unfold rootSum
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm (t*t),mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn := hk.nonneg X
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he X).cost).trans ?_
  rw [ENNReal.toReal_ofReal (by have := zero_le_one.trans (twoCost_one ht x y X); positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (twoCost_le ht _ _ _) hn) (by norm_num)

variable [NeZero P.L]

theorem bulk_charge (room : Room A) (h : A.Critical g m) (n : ℕ) (ha : 29 ≤ a)
    (x y : Site (a*P.L)) (ht : 1 ≤ t) {r : Sm → ℝ} (hr : ∀ ζ, 1 ≤ r ζ) :
    Charge a A x y t r (noiseK a A g m n) (bulkCost (a*P.L) A g m n) := by
  obtain ⟨hk,hb⟩ := torusK_uniform room h n (ha.trans (Nat.le_mul_of_pos_right a P.odd.pos))
  have hu := torusK_local (a := a*P.L) A g m n
  unfold noiseK
  have hh : (fun φ Y => (1:Sm → ℂ) * inNoise (L := P.L) ε φ (torusK A g m n (a*P.L)) Y) =
      (fun φ => inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))) := by simp
  rw [← hh]
  refine charge_of_jet ht hr hu hb.nonneg (fun Y => (hk Y).1.enlarge (hb.nonneg _) (by linarith [P.κp]))
    _ measurable_const hb.nonneg ?_
  intro Y _ ζ
  change ‖(1:ℂ)‖ * _ ≤ _
  rw [norm_one,one_mul]
  exact (le_mul_of_one_le_right (hb.nonneg Y) (twoCost_one ht _ _ _)).trans
    (le_mul_of_one_le_right (mul_nonneg (hb.nonneg _) (zero_le_one.trans (twoCost_one ht _ _ _)))
      (atCost_one (hr _) _ _))

end
end ConformalPhi4.Volume
