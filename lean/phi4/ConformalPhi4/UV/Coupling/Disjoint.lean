import ConformalPhi4.UV.Coupling.Joint
import ConformalPhi4.WardPrincipalAverage

/-! 互不相交的因子只需按其所在的块支付调节子。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Polymer
variable {X Y : Finset Blk} {h κ b r : ℝ} {x : Space Y}
    {ι : Type*} {F G : ι → Space Y → ℂ} {n : ℕ}

def times (n : ℕ) (b : ℝ) := (max 1 (2*b))^n
lemma times_one (n : ℕ) (b : ℝ) : 1 ≤ times n b := one_le_pow₀ (le_max_left _ _)

lemma cost_le (hb : 0 ≤ b) {m : ℕ} (hm : m ≤ n) : (2*b)^m ≤ times n b :=
  (pow_le_pow_left₀ (by positivity) (le_max_right ..) _).trans
    (pow_le_pow_right₀ (le_max_left ..) hm)

lemma JetPair.prod_const (S : Finset ι) (hn : S.card ≤ n) (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (H : ∀ i ∈ S, JetPair h r b x (F i) (G i)) :
    JetPair h r (times n b) x (fun y => ∏ i ∈ S, F i y) (fun y => ∏ i ∈ S, G i y) :=
  (JetPair.prod S hh hr (B := fun _ => b) H).mono hr (by rw [Finset.prod_const]; exact cost_le hb hn)

lemma JetPair.sum_const (S : Finset ι) (hn : S.card ≤ n) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (H : ∀ i ∈ S, JetPair h r b x (F i) (G i)) :
    JetPair h r (n*b) x (fun y => ∑ i ∈ S, F i y) (fun y => ∑ i ∈ S, G i y) :=
  (JetPair.sum S hr (B := fun _ => b) H).mono hr (by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb)

lemma JetPair.zero (hb : 0 ≤ b) (hr : 0 ≤ r) (x : Space Y) :
    JetPair h r b x (fun _ => 0) (fun _ => 0) :=
  (JetPair.const h r x 0).mono hr (by simpa using hb)

def chargeReg (κ : ℝ) (X : Finset Blk) (z w : Space Y) :=
  (∏ l ∈ X, regBlock κ z l) * (∏ l ∈ X, regBlock κ w l)

lemma disjoint_reg (hk : 0 ≤ κ) (S : Finset (Finset Blk))
    (hd : (↑S : Set (Finset Blk)).PairwiseDisjoint id) (hu : U S ⊆ Y) (z : Space Y) :
    (∏ X ∈ S, ∏ l ∈ X, regBlock κ z l) ≤ largeReg κ z := by
  rw [← show (∏ l ∈ U S, regBlock κ z l) = ∏ X ∈ S, ∏ l ∈ X, regBlock κ z l from prod_biUnion hd]
  refine le_trans ?_ (reg_restrict κ z (Subset.refl Y)).symm.le
  exact prod_le_prod_of_subset_of_one_le hu (fun _ _ => zero_le_one.trans (regBlock_one hk z _))
    (fun _ _ _ => regBlock_one hk z _)

lemma JetPair.disjoint {F G : Finset Blk → Space Y → ℂ}
    (S : Finset (Finset Blk)) (hn : S.card ≤ n)
    (hd : (↑S : Set (Finset Blk)).PairwiseDisjoint id) (hu : U S ⊆ Y)
    (z w : Space Y) (hk : 0 ≤ κ) (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (H : ∀ X ∈ S, JetPair h r (b * chargeReg κ X z w) x (F X) (G X)) :
    JetPair h r (times n b * (largeReg κ z * largeReg κ w)) x
      (fun y => ∏ X ∈ S, F X y) (fun y => ∏ X ∈ S, G X y) := by
  refine (JetPair.prod S hh hr (B := fun X => b * chargeReg κ X z w) H).mono hr ?_
  have hp (a : Space Y) : 0 ≤ ∏ X ∈ S, ∏ l ∈ X, regBlock κ a l :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => zero_le_one.trans (regBlock_one hk a _)
  simp only [chargeReg,← mul_assoc (2:ℝ) b,prod_mul_distrib,Finset.prod_const]
  rw [← mul_pow]
  exact mul_le_mul (cost_le hb hn)
    (mul_le_mul (disjoint_reg hk S hd hu z) (disjoint_reg hk S hd hu w) (hp _) (Real.exp_pos _).le)
    (mul_nonneg (hp _) (hp _)) (zero_le_one.trans (times_one ..))

lemma JetPair.shrink {L : ℕ} (ho : Odd L) {d : ℝ} (hd : 0 ≤ d) (hu : ∀ x ∈ X, up (L := L) x ∈ Y)
    {f g : Space X → ℂ} (H : JetPair h r b (shrinkField ho d hu x) f g) :
    JetPair h r b x (fun y => f (shrinkField ho d hu y)) (fun y => g (shrinkField ho d hu y)) :=
  ⟨H.pos,H.left.shrink ho hu d hd,H.right.shrink ho hu d hd,
    (fieldJet_shrink_le ho hd hu H.left h x).trans H.fst,
    (fieldJet_shrink_le ho hd hu H.right h x).trans H.snd,
    (fieldJet_shrink_le ho hd hu (f := f-g) (H.left.sub H.right) h x).trans H.gap⟩

lemma JetPair.norm {f g : Space X → ℂ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (H : ∀ φ, JetPair h r (b * largeReg κ φ) φ f g) :
    fieldNorm h κ (f-g) ≤ ENNReal.ofReal (b*r) := by
  apply fieldNorm_le_of_jet
  intro φ
  refine (H φ).gap.trans_eq ?_
  rw [mul_right_comm,ENNReal.ofReal_mul (mul_nonneg hb hr)]

end
end ConformalPhi4.Flow.FC.UV.Coupling

