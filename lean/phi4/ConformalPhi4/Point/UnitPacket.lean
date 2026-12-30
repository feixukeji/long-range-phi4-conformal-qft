import ConformalPhi4.Point.UnitLift

/-! 同层校正的有限和无限体积代表。校正必须覆盖收集的整块集
及所有参与的标记根。任意少量正权损失即可换出距离增益。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Polymer Classical
open Point.Labels EndPoint BMS.Reality
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C H p t d : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {ι : Type} [DecidableEq ι] {s : Finset ι} {F : Dynamics.Frame A g m C H}
  {X B : Finset Blk} {x y : Blk} {n : ℕ} {b : ι → Blk} {a : ι → ℝ}

lemma unit_value_at (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (B : Finset Blk) (u : ι → Data A) (s : Finset ι)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    contacts A g m n B u s X φ = unitPart (Tch P.L) B
      (fun x => Complex.exp (-BMS.Unit.eval (EndPoint.potentialAt A g m n) φ {x}))
      (BMS.Unit.eval (A.bulkInput g m n) φ) (fun i => BMS.Unit.eval (u i) φ) s X := by
  simp only [contacts,unitPart,Point.Labels.mixed,Point.Labels.coeff,Finset.sum_apply,
    Pi.smul_apply,attach]
  refine sum_congr rfl fun t _ => ?_
  have he : BMS.Unit.eval (corners (A.bulkInput g m n) u t) φ =
      corners (BMS.Unit.eval (A.bulkInput g m n) φ) (fun i => BMS.Unit.eval (u i) φ) t := by
    funext Y
    simp only [BMS.Unit.eval,corners,Pi.add_apply,Finset.sum_apply]
    split <;> simp
  rw [he]

lemma contacts_cover (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (u : ι → Data A) (s : Finset ι)
    (hx : x ∈ B) : ∀ X, x ∉ X → ∀ φ, contacts A g m n B u s X φ = 0 := by
  intro X hn φ
  rw [unit_value_at]
  exact part_anchor _ _ _ _ _ hx _ hn

lemma contacts_root (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (u : ι → Data A) (B : Finset Blk)
    {j : ι} (hj : j ∈ s) (h : ∀ Y, y ∉ Y → ∀ ψ, u j Y ψ = 0) :
    ∀ X, y ∉ X → ∀ φ, contacts A g m n B u s X φ = 0 := by
  intro X hn φ
  rw [unit_value_at]
  exact part_at _ _ _ _ hj (eval_anchor (A := A) h φ) _ hn

lemma attach_real (H : A.Critical g m) (n : ℕ) (B : Finset Blk)
    (v : ∀ i, A.V (b i)) (h : ∀ i ∈ s, RealData (v i).val) :
    RealData (contacts A g m n B (markValues v) s) := by
  have hr := A.input_real g m n
  refine real_coeff (A := A) fun q hq => ?_
  let k := corners (A.bulkInput g m n) (markValues v) q
  have hv : RealData k := by
    intro X φ
    have h₀ : RealData (A.bulkInput g m n) := stepInput_real hr (H.adm n).support _
    simp only [k,corners,markValues,Pi.add_apply,Finset.sum_apply,map_add,map_sum,h₀ X φ]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => h _ (hq hi) X φ)
  have hf (X) : Regular (k X) := by
    unfold k corners markValues
    rw [Pi.add_apply,Finset.sum_apply]
    refine (regular_bulk H n X).add ?_
    rw [show (∑ i ∈ q, (v i).val X) = (fun φ => ∑ i ∈ q, (v i).val X φ) by funext φ; rw [Finset.sum_apply]]
    exact Regular.sum _ fun i _ => (Anchored.spec (v i)).regular X
  let K : Family A := fun X => (hf X).choose
  have he : values K = k := funext fun X => (hf X).choose_spec
  change RealData (attach A g m n B k)
  rw [← he,attach_eq]
  refine Reality.unit _ _ (show RealData (values K) by rw [he]; exact hv) fun l φ => ?_
  rw [physicalWeight,← Complex.exp_conj,map_neg,potential_real
    (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1)]

variable [NeZero P.L]

def Weighted (p : ℝ) (z : Packet A) (a : ℝ) :=
  ActivityBall A 0 p P.κ z.value.val a

theorem contacts_packet (G : F.Context U) (room : Room A) (n : ℕ) (hB : IsPoly P.L 0 B)
    (h₈ : B.card ≤ 8) (hy : y ∈ B) (hp : 0 ≤ p) (ht : 0 ≤ t) (hpt : p+t ≤ 1)
    (v : ι → Packet A) (hv : ∀ i ∈ s, Weighted (p+t) (v i) (a i)) (ha : ∀ i ∈ s, 0 < a i)
    (hr : ∀ i ∈ s, (v i).IsReal)
    (hx : x ∈ B ∨ ∃ j ∈ s, (v j).site = x)
    (hd : d = 0 ∨ BlockGap {y} {x} d) :
    ∃ w : Packet A, w.site = y ∧ w.seq = seqContacts A g m n B (fun i => (v i).seq) s ∧
      w.IsReal ∧ Weighted p w ((2:ℝ)^(-t*d/2) * (unitCost P s.card * ∏ i ∈ s, a i)) := by
  let u := fun i => (v i).value
  let Z := contacts A g m n B (markValues u) s
  have hY := contacts_cover A g m n (markValues u) s hy
  have hX : ∀ X, x ∉ X → ∀ φ, Z X φ = 0 := by
    rcases hx with hx|⟨j,hj,rfl⟩
    · exact contacts_cover _ _ _ _ _ _ hx
    exact contacts_root A g m n _ B hj (Anchored.spec (u j)).anchor
  have hb := (contacts_price u G n hB h₈ (add_nonneg hp ht) hpt
    (fun i hi => (hv i hi).large_le) ha).discount ht hY hX hd
  have hm := (hb.drop hp).large_le
  have hz : AtMark A 0 {y} Z :=
    ⟨hb.support,fun X hn => hY X (fun e => hn (singleton_subset_iff.mpr e)),hb.regular⟩
  obtain ⟨w,hw,_⟩ := real_vector hb.nn hb.nn hz (mem_singleton_self _) (attach_real F.critical n B u hr)
    hm ((PairPlan.mixed_le F.small _).trans hm)
  have h₁ := before_contacts room F.critical n hB (s := s) (b := fun i => (v i).site)
    (W := fun i => (v i).seq) (v := markValues u) (fun i _ => (v i).before) hb.regular hb.support hy
  refine ⟨⟨y,hB.2 _ hy,w.val,_,show BeforeShift _ _ _ w.val.val from hw.symm ▸ h₁⟩,rfl,rfl,w.property,?_⟩
  exact show ActivityBall A 0 p P.κ w.val.val _ from hw.symm ▸ hb

end
end ConformalPhi4.Volume
