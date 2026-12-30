import ConformalPhi4.WardLayerConnected

/-! A terminal gas at a single scale. This works for quotient and
ordinary sites with the same degree bound. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow BMS GasLog Cluster Polymer Extraction Ins Jet Classical

variable {ι : Type} {T : ι → ι → Prop} {Λ X Y : Finset ι}
  {v : ι → ℝ} {k : Finset ι → ℝ} {θ δ : ℝ} {d : ℕ}

def activity (v : ι → ℝ) (k : Finset ι → ℝ) (Y : Finset ι) :=
  k Y * ∏ x ∈ Y, Real.exp (v x)

def outsideGas (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → ℝ) (k : Finset ι → ℝ) :=
  gOut T Λ (fun x => Real.exp (-v x)) k

def endRatio (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → ℝ) (k : Finset ι → ℝ) (X : Finset ι) :=
  outsideGas T Λ v k X / outsideGas T Λ v k ∅

def Gap (T : ι → ι → Prop) (Λ X Y : Finset ι) (d : ℕ) : Prop :=
  ∀ Z ∈ bridges T Λ (nbr T Λ X) (nbr T Λ Y), d ≤ 2*Z.card

structure EndGas (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → ℝ) (k : Finset ι → ℝ)
    (δ θ : ℝ) : Prop where
  hyp : HypR T Λ 27 (fun Y _ => (activity v k Y : ℂ)) (fun Y => |activity v k Y|) θ 4096
  cost : ∀ x ∈ Λ, |v x| ≤ δ
  supp : ∀ Y, ¬ Conn T Y → k Y = 0
  pos : 0 ≤ θ
  small : δ + 6*θ ≤ Real.log 2/2

lemma outside_eq (hr : ∀ x, T x x) (hx : X ⊆ Λ) :
    outsideGas T Λ v k X = Real.exp (-(∑ x ∈ Λ \ X, v x)) *
      Xi T (activity v k) (Λ \ nbr T Λ X) := by
  have h : (fun Y => (∏ x ∈ Y, Real.exp (-v x))⁻¹ * k Y) = activity v k := by
    funext Y
    rw [← prod_inv_distrib,mul_comm,activity]
    congr 1
    exact prod_congr rfl fun x _ => by rw [Real.exp_neg,inv_inv]
  rw [outsideGas,gOut_eq hr (fun _ => (Real.exp_pos _).ne') _ hx,h,
    ← Real.exp_sum,sum_neg_distrib]

lemma outside_empty (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → ℝ) (k : Finset ι → ℝ) :
    outsideGas T Λ v k ∅ = gasOn T Λ (fun x => Real.exp (-v x)) k := by
  rw [outsideGas,gOut,filter_true_of_mem (fun _ _ _ _ _ hx => (notMem_empty _ hx).elim)]
  simp only [empty_union,gasOn]

lemma ratio_formula (hr : ∀ x, T x x)
    (hp : ∀ U ⊆ Λ, 0 < Xi T (activity v k) U) (hx : X ⊆ Λ) :
    0 < outsideGas T Λ v k ∅ ∧ 0 < endRatio T Λ v k X ∧
    Real.log (endRatio T Λ v k X) = (∑ x ∈ X, v x) -
      holeLog T Λ (activity v k) (nbr T Λ X) := by
  have h₁ := hp (Λ \ nbr T Λ X) sdiff_subset
  have h₂ := hp Λ subset_rfl
  have h₃ := mul_pos (Real.exp_pos (-(∑ x ∈ Λ \ X, v x))) h₁
  have h₄ := mul_pos (Real.exp_pos (-(∑ x ∈ Λ, v x))) h₂
  have hn : nbr T Λ ∅ = ∅ := by simp [nbr]
  rw [endRatio,outside_eq hr hx,outside_eq hr (empty_subset _),hn,sdiff_empty]
  refine ⟨h₄,div_pos h₃ h₄,?_⟩
  rw [Real.log_div h₃.ne' h₄.ne',Real.log_mul (Real.exp_pos _).ne' h₁.ne',
    Real.log_mul (Real.exp_pos _).ne' h₂.ne',Real.log_exp,Real.log_exp,holeLog]
  linarith only [sum_sdiff hx (f := v)]

lemma nbr_union (T : ι → ι → Prop) (Λ X Y : Finset ι) :
    nbr T Λ (X ∪ Y) = nbr T Λ X ∪ nbr T Λ Y := by
  ext i; simp only [nbr,mem_filter,mem_union]; grind

lemma cross_estimate {a : Finset ι → ℝ → ℝ} {z : Finset ι → ℝ}
    (h : HypR T Λ 27 (fun Y s => (a Y s : ℂ)) z θ 4096)
    (hn : ∀ Z, ¬ Conn T Z → ∀ s, a Z s = 0) (ht : 0 ≤ θ)
    (hx : X ⊆ Λ) (hd : Gap T Λ X Y d) :
    let F := fun s : ℝ => (crossLog T Λ (fun Z => a Z s) (nbr T Λ X) (nbr T Λ Y) : ℂ)
    D2at F 0 ∧ Jet.J F 0 ≤ X.card * (6 * θ) / 2^d := by
  have hl := BMS.Orbit.layer_number
  have hb := crossLog_decay h hn ht (by exact_mod_cast hl) _ _ hd
  refine ⟨hb.1,hb.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  have hcard : ((nbr T Λ X).card:ℝ) ≤ 27 * X.card := by exact_mod_cast card_nbr h.deg hx
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ X.card * (6*θ) by positivity)]

variable (H : EndGas T Λ v k δ θ)
include H

theorem EndGas.formula (hx : X ⊆ Λ) :
    0 < outsideGas T Λ v k ∅ ∧ 0 < endRatio T Λ v k X ∧
      Real.log (endRatio T Λ v k X) = (∑ x ∈ X, v x) -
        holeLog T Λ (activity v k) (nbr T Λ X) :=
  ratio_formula H.hyp.refl (fun _ hu => Xi_pos (a := fun Y _ => activity v k Y) H.hyp _ hu) hx

theorem EndGas.cross (hx : X ⊆ Λ) (hg : Gap T Λ X Y d) :
    |crossLog T Λ (activity v k) (nbr T Λ X) (nbr T Λ Y)| ≤ X.card * (6*θ) / 2^d := by
  have hn (Z) (hz : ¬ Conn T Z) (_ : ℝ) : activity v k Z = 0 := by rw [activity,H.supp _ hz,zero_mul]
  have he := (norm_le_J _ _).trans (cross_estimate (a := fun Y _ => activity v k Y)
    H.hyp hn H.pos hx hg).2
  simpa only [Complex.norm_real,Real.norm_eq_abs] using he

theorem EndGas.log_bound (hx : X ⊆ Λ) :
    |Real.log (endRatio T Λ v k X)| ≤ X.card * (δ + 6*θ) := by
  have hh := H.cross hx (Y := X) (d := 0) (fun _ _ => Nat.zero_le _)
  rw [crossLog,union_idempotent,add_sub_cancel_right,pow_zero,div_one] at hh
  rw [(H.formula hx).2.2,mul_add]
  refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) hh)
  exact (sum_le_sum (fun i hi => H.cost i (hx hi))).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem EndGas.upper_log (hx : X ⊆ Λ) :
    Real.log (endRatio T Λ v k X) ≤ X.card * (Real.log 2/2) :=
  (le_abs_self _).trans ((H.log_bound hx).trans (mul_le_mul_of_nonneg_left H.small (by positivity)))

theorem EndGas.single (hx : X ⊆ Λ) (hd : 0 ≤ δ) :
    0 < endRatio T Λ v k X ∧ endRatio T Λ v k X ≤ 2^X.card ∧
    |endRatio T Λ v k X - 1| ≤ 2^X.card * (2/Real.log 2) * (δ+6*θ) := by
  have hp := (H.formula hx).2.1
  have ht := Real.log_pos one_lt_two
  refine ⟨hp,?_,exp_close hp one_pos (H.upper_log hx)
    (by rw [Real.log_one]; positivity)
    (by rw [Real.log_one,sub_zero]; exact H.log_bound hx) (by have := H.pos; positivity)⟩
  rw [← Real.log_le_log_iff hp (by positivity),Real.log_pow]
  exact (H.upper_log hx).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem EndGas.connected (hx : X ⊆ Λ) (hy : Y ⊆ Λ) (hd : Disjoint X Y)
    (hg : Gap T Λ X Y d) :
    |endRatio T Λ v k (X ∪ Y) - endRatio T Λ v k X * endRatio T Λ v k Y| ≤
      2^(X.card+Y.card) * (2/Real.log 2) * (6*θ / 2^d) := by
  have hu := union_subset hx hy
  have hp (A) (ha : A ⊆ Λ) := (H.formula ha).2.1
  have he := H.cross hx hg
  have hn := H.pos
  refine exp_close (hp _ hu) (mul_pos (hp _ hx) (hp _ hy)) ?_ ?_ ?_ (by positivity)
  · rw [← card_union_of_disjoint hd]; exact H.upper_log hu
  · rw [Real.log_mul (hp _ hx).ne' (hp _ hy).ne',Nat.cast_add,add_mul]
    exact add_le_add (H.upper_log hx) (H.upper_log hy)
  rw [Real.log_mul (hp _ hx).ne' (hp _ hy).ne',(H.formula hu).2.2,(H.formula hx).2.2,
    (H.formula hy).2.2,sum_union hd,nbr_union]
  have hlog : ∀ x y a b c : ℝ, x+y-c-(x-a+(y-b)) = a+b-c := by intros; ring
  rw [hlog,← crossLog,← mul_div_assoc]
  exact he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by simp) (by positivity)) (by positivity))

end
end ConformalPhi4.Volume
