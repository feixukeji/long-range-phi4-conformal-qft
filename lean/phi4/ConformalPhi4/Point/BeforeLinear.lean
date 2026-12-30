import ConformalPhi4.Point.MovingPath

/-! 保留有限体积代表的线性组合。对每个固定深度，
零读数表示充分大的环面上对所有周期场恒为零。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Polymer Extraction Ins Dynamics
local instance (priority := high) markDecEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m b c : ℝ} {A : D.Dynamics P ε} {a n : ℕ} [NeZero a]
  {X : Finset Blk} {w v : Sequence} {k l : Data A} {y : Blk}

def blendMark {a : ℕ} (w v : Activities a) (t : ℝ) : Activities a :=
  fun Y φ => w Y φ + (t:ℂ) * v Y φ

lemma NormBound.blend {p q : Activities a} (hp : NormBound A P.κ p b)
    (hq : NormBound A P.κ q c) (t : ℝ) :
    NormBound A P.κ (blendMark p q t) (b+‖(t:ℂ)‖*c) := by
  obtain ⟨hp,hs,k,hk,hr,hb⟩ := hp
  obtain ⟨hq,hu,j,hj,ht,hc⟩ := hq
  let j' := fun Y => ‖(t:ℂ)‖ * j Y
  have ht' : RootBound ((P.L:ℝ)^5) j' (‖(t:ℂ)‖*c) := by
    refine ⟨fun Y => mul_nonneg (norm_nonneg _) (ht.nonneg _),fun x => ?_⟩
    unfold rootSum j'
    simp_rw [mul_left_comm _ ‖(t:ℂ)‖,← mul_sum]
    exact mul_le_mul_of_nonneg_left (ht.bound x) (norm_nonneg _)
  refine ⟨?_,?_,k+j',?_,hr.add ht',fun Y => (hb Y).add ((hc Y).smul _)⟩
  · refine (local_iff _).mpr fun Y => ?_
    exact ((local_iff _).mp hp Y).add (measurable_const.mul ((local_iff _).mp hq Y))
  · intro Y hY
    funext φ
    simp [blendMark,hs _ hY,hu _ hY]
  · intro Y hY
    simp [j',hk _ hY,hj _ hY]

omit [NeZero a] in
lemma Carries.blend {p q : Activities a} (hp : Carries p X) (hq : Carries q X) (t : ℝ) :
    Carries (blendMark p q t) X := by
  intro x hx Y hY
  funext φ
  simp [blendMark,hp x hx Y hY,hq x hx Y hY]

def blendSeq (w v : Sequence) (t : ℝ) : Sequence := fun a _ => blendMark (w a) (v a) t

theorem BeforeShift.blend (hw : BeforeShift A X w k) (hv : BeforeShift A X v l) (t : ℝ) :
    BeforeShift A X (blendSeq w v t) (k + t • l) := by
  have he (Y) (φ) : evalData A (k + t • l) Y φ =
      evalData A k Y φ + (t:ℂ) * evalData A l Y φ := by
    simp [evalData,Complex.real_smul]
  refine ⟨hw.poly,?_,?_,?_,?_⟩
  · intro α _ f Y hY
    simp_rw [he]
    exact (hw.read α f Y hY).add (measurable_const.mul (hv.read α f Y hY))
  · intro Y hY φ
    rw [he,hw.valid Y hY,hv.valid Y hY,mul_zero,zero_add]
  · obtain ⟨b,hb⟩ := hw.bound
    obtain ⟨c,hc⟩ := hv.bound
    refine ⟨b+‖(t:ℂ)‖*c,?_⟩
    filter_upwards [hb,hc] with a h₁ h₂ _ using
      ⟨h₁.1.blend h₂.1 _,h₁.2.blend h₂.2 _⟩
  intro Y hY
  filter_upwards [hw.localEq Y hY,hv.localEq Y hY] with a h₁ h₂ _ φ hp
  rw [blendSeq,blendMark,h₁ φ hp,h₂ φ hp,he]

variable [NeZero P.L]

lemma density_blend (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (p q : Activities a) (t : ℝ) (φ : Sm) :
    density₁ a A g m n 0 (blendMark p q t) φ =
      density₁ a A g m n 0 p φ + (t:ℂ) * density₁ a A g m n 0 q φ := by
  simp only [density₁,Marked,insertOne,atField,blendMark,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum,mul_add]
  ring

def SameMark (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (w v : Sequence) :=
  ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a,
    density₁ a A g m n 0 (w a) φ = density₁ a A g m n 0 (v a) φ

def NullMark (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset Blk) (k : Data A) :=
  ∃ w : Sequence, BeforeShift A X w k ∧
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a, density₁ a A g m n 0 (w a) φ = 0

theorem SameMark.null (h : SameMark A g m n w v) (hw : BeforeShift A X w k)
    (hv : BeforeShift A X v l) : NullMark A g m n X (k-l) := by
  have h₀ := hw.blend hv (-1)
  rw [neg_one_smul,← sub_eq_add_neg] at h₀
  refine ⟨_,h₀,?_⟩
  filter_upwards [h] with a ha _ φ hp
  unfold blendSeq
  rw [density_blend,ha φ hp,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,
    add_neg_cancel]

theorem NullMark.blend (hk : NullMark A g m n X k) (hl : NullMark A g m n X l) (t : ℝ) :
    NullMark A g m n X (k+t • l) := by
  obtain ⟨w,hw,hw'⟩ := hk
  obtain ⟨v,hv,hv'⟩ := hl
  refine ⟨_,hw.blend hv t,?_⟩
  filter_upwards [hw',hv'] with a h₁ h₂ _ φ hp
  unfold blendSeq
  rw [density_blend,h₁ φ hp,h₂ φ hp,mul_zero,zero_add]

theorem SameMark.remove (h : SameMark A g m n w v) (hw : BeforeShift A X w k)
    (hl : NullMark A g m n X l) :
    ∃ u : Sequence, BeforeShift A X u (k-l) ∧ SameMark A g m n u v := by
  obtain ⟨u,hu,hu'⟩ := hl
  have h₀ := hw.blend hu (-1)
  rw [neg_one_smul,← sub_eq_add_neg] at h₀
  refine ⟨_,h₀,?_⟩
  filter_upwards [h,hu'] with a h₁ h₂ _ φ hp
  unfold blendSeq
  rw [density_blend,h₁ φ hp,h₂ φ hp,mul_zero,add_zero]

end
end ConformalPhi4.Volume
