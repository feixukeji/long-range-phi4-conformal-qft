import ConformalPhi4.UV.Coupling.Cells
import ConformalPhi4.UV.Coupling.Disjoint

/-! 从同场的 Q 比较到有涨落位移的 K、P 两类因子。
Q 的比较仅需检查至多两个块。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {C d : ℝ} {Y : Finset Blk} {l : Blk}
local notation "V" => Space Y

abbrev qInput (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (X : Finset Blk) :=
  qFactor (X := X) (hσ := O.S.rg.hσ) P.L (O.x k).g (O.x k).m J.D.cov.C (O.x k).w

def QGap (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (d : ℝ) :=
  ∀ X, IsPoly P.L 0 X → X.card ≤ 2 →
    fieldNorm O.S.rg.h P.κ (qInput O (O.J k) k X - qInput O J k X) ≤ ENNReal.ofReal d

lemma QGap.all (hq : QGap O J k d) (hx : IsPoly P.L 0 X) :
    fieldNorm O.S.rg.h P.κ (qInput O (O.J k) k X - qInput O J k X) ≤ ENNReal.ofReal d := by
  by_cases h : X.card ≤ 2
  · exact hq _ hx h
  have he (I) : qInput O I k X = fun _ => 0 := by
    funext x; simp [qInput,qFactor,localQ,tX_empty (show 3 ≤ X.card by omega)]
  rw [he,he,sub_self]
  change fieldNorm _ _ (fun _ => 0) ≤ _
  simp [fieldNorm]

def qCost (O : Orbit P ε) (C : ℝ) := max 1 (C * O.S.gbar ^ (1/2:ℝ))
def inputCost (O : Orbit P ε) (C : ℝ) :=
  movingCost O.S.rg.h (qCost O C) + movingCost O.S.rg.h (remCost O)

lemma moving_nonneg {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) : 0 ≤ movingCost h b :=
  add_nonneg hb (mul_nonneg zero_le_two (shiftCost_nn hh hb))

lemma inputCost_nn (O : Orbit P ε) (C : ℝ) : 0 ≤ inputCost O C :=
  add_nonneg (moving_nonneg O.hpos.le (zero_le_one.trans (le_max_left ..)))
    (moving_nonneg O.hpos.le (remCost_nn O))

lemma pCost_nn (O : Orbit P ε) : 0 ≤ pCost O.S.rg.h :=
  add_nonneg (moving_nonneg O.hpos.le (zero_le_two.trans cellPrice_pos))
    (zero_le_two.trans cellPrice_pos)

lemma q_bound (hw : Wide O C) (he : P.A * ε ≤ 1) (I : O.S.rg.Shell) (k : ℕ)
    (hx : IsPoly P.L 0 X) :
    Order.fieldNorm 10 O.S.rg.h P.κ (qInput O I k X) ≤ ENNReal.ofReal (qCost O C) := by
  obtain ⟨_,_,_,H⟩ := hw I
  exact (le_polymerNorm P.odd.pos le_rfl hx (fun Y =>
    Order.fieldNorm 10 O.S.rg.h P.κ (qInput O I k Y))).trans
    ((H.qBound 0 _ _ _ (O.coupling6 he k) (O.adm k).kernels).1.trans
      (ENNReal.ofReal_le_ofReal (le_max_right ..)))

lemma q_reg (O : Orbit P ε) {I : O.S.rg.Shell} (h : Bulk.bounded O I) (k : ℕ)
    (hx : IsPoly P.L 0 X) : Regular (qInput O I k X) := by
  have ht := Bulk.trace O hx.2
  exact (ht.localQ_regular _ _ (Bulk.finite O k) (Bulk.bound O I h X)).mul
    (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp

theorem input_pair (hw : Wide O C) (he : P.A * ε ≤ 1) (ht : O.Ten)
    (h₁ : Bulk.bounded O (O.J k)) (h₂ : Bulk.bounded O J)
    (hq : QGap O J k d) (hd : 0 ≤ d) (ζ : Sm) (hy : X ⊆ Y) (φ : Space X) :
    JetPair O.S.rg.h (rate O Y k d ζ)
      (inputCost O C * (largeReg P.κ (cut X (linked O k ζ) + φ) * largeReg P.κ (cut X ζ + φ))) φ
      (fun y => Bulk.input O (O.J k) k X (cut X (linked O k ζ) + y))
      (fun y => Bulk.input O J k X (cut X ζ + y)) := by
  by_cases hx : IsPoly P.L 0 X
  swap
  · have hz (I : O.S.rg.Shell) : ∀ ψ, Bulk.input O I k X ψ = 0 :=
      stepInputK_supported _ (O.adm k).support X hx
    have hz' (I : O.S.rg.Shell) (t : Sm) :
        (fun y : Space X => Bulk.input O I k X (cut X t + y)) = fun _ => 0 :=
      funext fun _ => hz I _
    rw [hz',hz']
    exact JetPair.zero (mul_nonneg (inputCost_nn ..) (mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le)) (rate_nn O Y k hd ζ) φ
  have hb : 1 ≤ qCost O C := le_max_left .. 
  have hm : ∃ K : Order.Activity 10 6 (by decide) X, K.toFun = qInput O (O.J k) k X := by
    refine ⟨TenRegular.make (TenRegular.qFactor_ten (L := P.L) (Bulk.trace O hx.2) 0
      (O.x k).g (O.x k).m (Bulk.finite O k) (Bulk.bound O (O.J k) h₁ X)),rfl⟩
  have ha := shifted_pair ((by norm_num : (1:ℝ) ≤ 30).trans O.S.width) P.κp.le
    (zero_le_one.trans hb) hd (q_reg O h₁ k hx) (q_reg O h₂ k hx) hm
    (q_bound hw he _ _ hx) ((lower_norm ..).trans (q_bound hw he _ _ hx))
    ((hq.all hx).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hd hb)))
    (cut X (linked O k ζ)) (cut X ζ) φ (rate_le O k d ζ hy)
  rw [inputCost,add_mul]
  exact ha.add (R_pair ht hx k hd ζ hy φ) (rate_nn O Y k hd ζ)

abbrev Family := ∀ X, Activity 6 (show 2 ≤ 6 by decide) X

lemma sub_pair (hw : Wide O C) (he : P.A * ε ≤ 1) (ht : O.Ten)
    (h₁ : Bulk.bounded O (O.J k)) (h₂ : Bulk.bounded O J)
    {K H : Family} (hK : (fun X => (K X).toFun) = Bulk.input O (O.J k) k)
    (hH : (fun X => (H X).toFun) = Bulk.input O J k)
    (hq : QGap O J k d) (hd : 0 ≤ d) (ζ : Sm) (hy : X ⊆ Y) (φ : V) :
    JetPair O.S.rg.h (rate O Y k d ζ)
      (inputCost O C * chargeReg P.κ X (cut Y (linked O k ζ)+φ) (cut Y ζ+φ)) φ
      (fun y => readSub K X (cut Y (linked O k ζ)+y)) (fun y => readSub H X (cut Y ζ+y)) := by
  have h := JetPair.restrict hy φ (input_pair hw he ht h₁ h₂ hq hd ζ hy (restrictField hy φ))
  have eq (z) (x : V) : restrictField hy (cut Y z + x) = cut X z + restrictField hy x := by
    rw [map_add,restrictField_restrictSmooth]
  simp only [readSub,dif_pos hy,eq,chargeReg,← reg_restrict P.κ _ hy]
  rw [show (K X).toFun = _ from congrFun hK X,show (H X).toFun = _ from congrFun hH X]
  exact h

def block (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (i : Bool) (l : Blk) (φ : V) :=
  singleWeight (O.x k).g (O.x k).m (variance O J i) l φ

def pBlock (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (l : Blk) (z φ : V) :=
  block O J k true l (z+φ) - block O J k false l φ

lemma block_reg (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (i : Bool) (hl : l ∈ Y) :
    Regular (fun φ : V => block O J k i l φ) :=
  singleWeight_regular _ _ _ hl (O.trace_one l)

lemma block_pair (hc : Cells O J k d) (hl : l ∈ Y) (φ : V) :
    JetPair O.S.rg.h d cellPrice φ (block O (O.J k) k false l) (block O J k false l) := by
  unfold block singleWeight
  simp only [dif_pos hl]
  exact JetPair.restrict (singleton_subset_iff.mpr hl) φ (hc false l _)

lemma pBlock_pair (hw : Wide O C) (he : P.A * ε ≤ 1) (hc : Cells O J k d)
    (hd : 0 ≤ d) (ζ : Sm) (hl : l ∈ Y) (φ : V) :
    JetPair O.S.rg.h (rate O Y k d ζ) (pCost O.S.rg.h) φ
      (pBlock O (O.J k) k l (cut Y (linked O k ζ))) (pBlock O J k l (cut Y ζ)) := by
  unfold pBlock block singleWeight
  simp only [dif_pos hl,map_add,cut,restrictField_restrictSmooth]
  exact JetPair.restrict (singleton_subset_iff.mpr hl) φ (p_pair hw he hc hd ζ hl _)

end
end ConformalPhi4.Flow.FC.UV.Coupling
