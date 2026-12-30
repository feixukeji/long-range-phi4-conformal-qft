import ConformalPhi4.Volume.ExpJet
import ConformalPhi4.Volume.Boundary

/-! Estimate (3.4) with up to two directional derivatives, for a real
terminal gas. Distances may be supplied by any lower bound on bridges. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS GasLog Cluster Polymer Extraction Ins Jet Classical

variable {ι : Type} {T : ι → ι → Prop} {Λ X Y : Finset ι}
  {v : ι → ℝ → ℝ} {k : Finset ι → ℝ → ℝ} {θ δ : ℝ} {d : ℕ}

def lineGas (v : ι → ℝ → ℝ) (k : Finset ι → ℝ → ℝ) (Y : Finset ι) (s : ℝ) :=
  activity (fun i => v i s) (fun Z => k Z s) Y

def lineRatio (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → ℝ → ℝ)
    (k : Finset ι → ℝ → ℝ) (X : Finset ι) (s : ℝ) : ℂ :=
  endRatio T Λ (fun i => v i s) (fun Z => k Z s) X

def logRatio (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → ℝ → ℝ)
    (k : Finset ι → ℝ → ℝ) (X : Finset ι) (s : ℝ) : ℂ :=
  (∑ i ∈ X, (v i s:ℂ)) - (holeLog T Λ (fun Z => lineGas v k Z s) (nbr T Λ X) : ℂ)

structure JetGas (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → ℝ → ℝ)
    (k : Finset ι → ℝ → ℝ) (δ θ : ℝ) : Prop where
  hyp : ∃ z, HypR T Λ 27 (fun Y s => (lineGas v k Y s : ℂ)) z θ 4096
  cost : ∀ i ∈ Λ, D2at (fun s => (v i s:ℂ)) 0 ∧ Jet.J (fun s => (v i s:ℂ)) 0 ≤ δ
  supp : ∀ Y, ¬ Conn T Y → ∀ s, k Y s = 0
  pos : 0 ≤ θ
  nonneg : 0 ≤ δ
  small : δ + 6*θ ≤ Real.log 2 / 10

variable (H : JetGas T Λ v k δ θ)
include H

theorem JetGas.formula (hx : X ⊆ Λ) :
    lineRatio T Λ v k X =ᶠ[𝓝 0] fun s => Complex.exp (logRatio T Λ v k X s) := by
  obtain ⟨z,h⟩ := H.hyp
  filter_upwards [HypR.pos_near (a := lineGas v k) h] with s hs
  have hp := ratio_formula (v := fun i => v i s) (k := fun Z => k Z s) h.refl hs hx
  simp only [lineRatio,logRatio,← Complex.ofReal_sum,← Complex.ofReal_sub,← Complex.ofReal_exp]
  exact congrArg Complex.ofReal ((Real.exp_log hp.2.1).symm.trans (congrArg Real.exp hp.2.2))

theorem JetGas.cross (hx : X ⊆ Λ) (hg : Gap T Λ X Y d) :
    let F := fun s => (crossLog T Λ (fun Z => lineGas v k Z s)
      (nbr T Λ X) (nbr T Λ Y) : ℂ)
    D2at F 0 ∧ Jet.J F 0 ≤ X.card * (6*θ)/2^d := by
  obtain ⟨_,h⟩ := H.hyp
  exact cross_estimate (a := lineGas v k) h
    (fun Z hn s => by simp [lineGas,activity,H.supp _ hn s]) H.pos hx hg

theorem JetGas.log_jet (hx : X ⊆ Λ) :
    D2at (logRatio T Λ v k X) 0 ∧ Jet.J (logRatio T Λ v k X) 0 ≤ X.card * (δ+6*θ) := by
  have he := H.cross hx (Y := X) (d := 0) (fun _ _ => Nat.zero_le _)
  simp only [crossLog,union_idempotent,add_sub_cancel_right,pow_zero,div_one] at he
  have hs := D2at.sum X (a := fun i s => (v i s:ℂ)) (fun i hi => (H.cost i (hx hi)).1)
  refine ⟨hs.sub he.1,(J_sub_le hs he.1).trans ?_⟩
  rw [mul_add]
  refine add_le_add ((J_sum_le X (a := fun i s => (v i s:ℂ)) (fun i hi => (H.cost i (hx hi)).1)).trans ?_) he.2
  · exact (sum_le_sum fun i hi => (H.cost i (hx hi)).2).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem JetGas.single (hx : X ⊆ Λ) :
    let r := lineRatio T Λ v k X
    D2at r 0 ∧ Jet.J r 0 ≤ 2^X.card ∧
      Jet.J (fun s => r s - 1) 0 ≤ 2^X.card * (8/Real.log 2) * (δ+6*θ) := by
  intro r
  obtain ⟨hd,hb⟩ := H.log_jet hx
  have ht := hb.trans (mul_le_mul_of_nonneg_left H.small (Nat.cast_nonneg X.card))
  have hh := Real.log_pos (one_lt_two : (1:ℝ)<2)
  have hu := H.formula hx
  refine ⟨hd.cexp.of_eventuallyEq hu,?_,?_⟩
  · rw [J_congr hu]
    refine (J_exp hd).trans ?_
    rw [← Real.exp_log (by positivity : (0:ℝ)<2^X.card),Real.log_pow,Real.exp_le_exp]
    linarith [mul_nonneg (Nat.cast_nonneg X.card) hh.le]
  · have he := J_exp_compare hd (d2at_const 0 0) (n := X.card)
      (by rw [J_const,norm_zero]; positivity) (δ := δ+6*θ)
      (by simpa using hb) (by have := H.pos; have := H.nonneg; positivity) H.small
    simp only [Complex.exp_zero] at he
    exact (J_congr (hu.sub (EventuallyEq.refl _ (fun _ => (1:ℂ))))).trans_le he

theorem JetGas.connected (hx : X ⊆ Λ) (hy : Y ⊆ Λ) (hd : Disjoint X Y) (hg : Gap T Λ X Y d) :
    let r := lineRatio T Λ v k
    Jet.J (fun s => r (X ∪ Y) s - r X s * r Y s) 0 ≤
      2^(X.card+Y.card) * (8/Real.log 2) * (6*θ/2^d) := by
  intro r
  let L := logRatio T Λ v k
  have hu := union_subset hx hy
  obtain ⟨h₁,b₁⟩ := H.log_jet hx
  obtain ⟨h₂,b₂⟩ := H.log_jet hy
  have he : (fun s => r (X ∪ Y) s - r X s * r Y s) =ᶠ[𝓝 0]
      (fun s => Complex.exp (L (X ∪ Y) s) - Complex.exp (L X s + L Y s)) := by
    filter_upwards [H.formula hx,H.formula hy,H.formula hu] with s h₁ h₂ h₃
    unfold r; rw [h₁,h₂,h₃,Complex.exp_add]
  have hθ := H.pos
  rw [J_congr he]
  refine J_exp_compare (H.log_jet hu).1 (h₁.add h₂) ((J_add_le h₁ h₂).trans ?_) ?_
    (by positivity) ?_
  · rw [Nat.cast_add,add_mul]
    exact add_le_add (b₁.trans (mul_le_mul_of_nonneg_left H.small (by positivity)))
      (b₂.trans (mul_le_mul_of_nonneg_left H.small (by positivity)))
  · have hh := (H.cross hx hg).2
    have hu' : (fun s => L (X ∪ Y) s - (L X s + L Y s)) =
        (fun s => (crossLog T Λ (fun Z => lineGas v k Z s)
          (nbr T Λ X) (nbr T Λ Y) : ℂ)) := by
      funext s
      simp only [L,logRatio,nbr_union,crossLog,sum_union hd,Complex.ofReal_sub,Complex.ofReal_add]
      ring
    rw [← hu'] at hh
    rw [mul_div_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by simp) (by positivity))
  exact (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans
    ((le_add_of_nonneg_left H.nonneg).trans H.small)

end
end ConformalPhi4.Volume
