import ConformalPhi4.UV.Coupling.Norm

/-! 同时控制两个端点及其差。乘积只多付与因子数有关的常数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {X : Finset Blk} {h r a b : ℝ} {x : Space X}
    {f g u v : Space X → ℂ}

lemma jet_add (hf : Regular f) (hg : Regular g) (h : ℝ) (x : Space X) :
    fieldJet h (fun y => f y + g y) x ≤ fieldJet h f x + fieldJet h g x := by
  obtain ⟨F,rfl⟩ := hf
  obtain ⟨G,rfl⟩ := hg
  exact fieldJet_add_le F G h x

lemma jet_sub (hf : Regular f) (hg : Regular g) (h : ℝ) (x : Space X) :
    fieldJet h (f-g) x ≤ fieldJet h f x + fieldJet h g x := by
  obtain ⟨F,rfl⟩ := hf
  obtain ⟨G,rfl⟩ := hg
  rw [show F.toFun - G.toFun = (F.add (G.smul (-1:ℂ))).toFun from
    funext fun y => by change F y - G y = F y + (-1:ℂ) • G y; rw [neg_one_smul,sub_eq_add_neg]]
  exact (fieldJet_add_le _ _ _ _).trans (add_le_add le_rfl (by
    simpa using fieldJet_smul_le (-1:ℂ) G h x))

structure JetPair (h r a : ℝ) (x : Space X) (f g : Space X → ℂ) : Prop where
  pos : 0 ≤ a
  left : Regular f
  right : Regular g
  fst : fieldJet h f x ≤ ENNReal.ofReal a
  snd : fieldJet h g x ≤ ENNReal.ofReal a
  gap : fieldJet h (f-g) x ≤ ENNReal.ofReal (a*r)

namespace JetPair

lemma mono (H : JetPair h r a x f g) (hr : 0 ≤ r) (hab : a ≤ b) :
    JetPair h r b x f g :=
  ⟨H.pos.trans hab,H.left,H.right,H.fst.trans (ENNReal.ofReal_le_ofReal hab),
    H.snd.trans (ENNReal.ofReal_le_ofReal hab),H.gap.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab hr))⟩

lemma relax (H : JetPair h r a x f g) (hr : r ≤ b) : JetPair h b a x f g :=
  ⟨H.pos,H.left,H.right,H.fst,H.snd,H.gap.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr H.pos))⟩

lemma const (h r : ℝ) (x : Space X) (c : ℂ) :
    JetPair h r ‖c‖ x (fun _ => c) (fun _ => c) :=
  ⟨norm_nonneg _,.const _,.const _,fieldJet_const_le ..,fieldJet_const_le ..,by rw [sub_self]; exact (fieldJet_const_le x h 0).trans (by simp)⟩

lemma add (H : JetPair h r a x f g) (K : JetPair h r b x u v) (hr : 0 ≤ r) :
    JetPair h r (a+b) x (fun y => f y + u y) (fun y => g y + v y) := by
  refine ⟨add_nonneg H.pos K.pos,H.left.add K.left,H.right.add K.right,?_,?_,?_⟩
  · rw [ENNReal.ofReal_add H.pos K.pos]
    exact (jet_add H.left K.left h x).trans (add_le_add H.fst K.fst)
  · rw [ENNReal.ofReal_add H.pos K.pos]
    exact (jet_add H.right K.right h x).trans (add_le_add H.snd K.snd)
  rw [show (fun y => f y + u y) - (fun y => g y + v y) =
      fun y => (f-g) y + (u-v) y from funext fun _ => add_sub_add_comm ..,
    add_mul,ENNReal.ofReal_add (mul_nonneg H.pos hr) (mul_nonneg K.pos hr)]
  exact (jet_add (H.left.sub H.right) (K.left.sub K.right) h x).trans (add_le_add H.gap K.gap)

lemma sub (H : JetPair h r a x f g) (K : JetPair h r b x u v) (hr : 0 ≤ r) :
    JetPair h r (a+b) x (fun y => f y - u y) (fun y => g y - v y) := by
  refine ⟨add_nonneg H.pos K.pos,H.left.sub K.left,H.right.sub K.right,?_,?_,?_⟩
  · rw [ENNReal.ofReal_add H.pos K.pos]
    exact (jet_sub H.left K.left h x).trans (add_le_add H.fst K.fst)
  · rw [ENNReal.ofReal_add H.pos K.pos]
    exact (jet_sub H.right K.right h x).trans (add_le_add H.snd K.snd)
  rw [show (fun y => f y - u y) - (fun y => g y - v y) =
      (f-g) - (u-v) from funext fun _ => sub_sub_sub_comm ..,
    add_mul,ENNReal.ofReal_add (mul_nonneg H.pos hr) (mul_nonneg K.pos hr)]
  exact (jet_sub (H.left.sub H.right) (K.left.sub K.right) h x).trans (add_le_add H.gap K.gap)

lemma mul (H : JetPair h r a x f g) (K : JetPair h r b x u v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    JetPair h r (2*(a*b)) x (fun y => f y * u y) (fun y => g y * v y) := by
  have ha := H.pos
  have hb := K.pos
  have hm : ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal (2*(a*b)) := by
    rw [← ENNReal.ofReal_mul ha]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ⟨by positivity,H.left.mul K.left,H.right.mul K.right,
    (fieldJet_mul_le H.left K.left hh x).trans ((mul_le_mul H.fst K.fst zero_le zero_le).trans hm),
    (fieldJet_mul_le H.right K.right hh x).trans ((mul_le_mul H.snd K.snd zero_le zero_le).trans hm),?_⟩
  rw [show (fun y => f y*u y) - (fun y => g y*v y) =
    fun y => (f-g) y*u y + g y*(u-v) y from funext fun y => by simp only [Pi.sub_apply]; ring]
  refine (jet_add ((H.left.sub H.right).mul K.left) (H.right.mul (K.left.sub K.right)) h x).trans
    ((add_le_add ((fieldJet_mul_le (H.left.sub H.right) K.left hh x).trans
      (mul_le_mul H.gap K.fst zero_le zero_le))
      ((fieldJet_mul_le H.right (K.left.sub K.right) hh x).trans
      (mul_le_mul H.snd K.gap zero_le zero_le))).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma restrict {Y : Finset Blk} (i : X ⊆ Y) (y : Space Y)
    (H : JetPair h r a (restrictField i y) f g) :
    JetPair h r a y (fun z => f (restrictField i z)) (fun z => g (restrictField i z)) :=
  ⟨H.pos,H.left.restrict i,H.right.restrict i,(fieldJet_restrict_le H.left i h y).trans H.fst,
    (fieldJet_restrict_le H.right i h y).trans H.snd,
    (fieldJet_restrict_le (f := f-g) (H.left.sub H.right) i h y).trans H.gap⟩

variable {ι : Type*} {F G : ι → Space X → ℂ} {B : ι → ℝ}

lemma prod (S : Finset ι) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (H : ∀ i ∈ S, JetPair h r (B i) x (F i) (G i)) :
    JetPair h r (∏ i ∈ S, 2 * B i) x (fun y => ∏ i ∈ S, F i y) (fun y => ∏ i ∈ S, G i y) := by
  induction S using Finset.induction_on with
  | empty => simpa using const h r x 1
  | @insert i S hi ih =>
    simp only [prod_insert hi,mul_assoc]
    exact (H i (mem_insert_self ..)).mul (ih fun j hj => H j (mem_insert_of_mem hj)) hh hr

lemma sum (S : Finset ι) (hr : 0 ≤ r)
    (H : ∀ i ∈ S, JetPair h r (B i) x (F i) (G i)) :
    JetPair h r (∑ i ∈ S, B i) x (fun y => ∑ i ∈ S, F i y) (fun y => ∑ i ∈ S, G i y) := by
  induction S using Finset.induction_on with
  | empty => simpa using const h r x 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (H i (mem_insert_self ..)).add (ih fun j hj => H j (mem_insert_of_mem hj)) hr

end JetPair

end
end ConformalPhi4.Flow.FC.UV.Coupling

