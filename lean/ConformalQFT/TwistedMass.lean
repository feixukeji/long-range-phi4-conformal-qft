import ConformalQFT.TwistedRead

/-! Operations on the weighted sum of directional jets. At an anchor
the entire sum is one rooted sum. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Activities Local At Carries reg along RootBound Supported)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option Elab.async false
local instance (priority := high) massEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} {h κ b c : ℝ} {X Y : Finset (Volume.Site a)}
    {u v : Sm → ℂ} {U V : Activities a}

lemma zero (h κ : ℝ) (X : Finset (Volume.Site a)) : NineBound h κ X 0 0 := by
  intro φ _ f _
  change ContDiff ℝ 9 (fun _ : ℝ => (0:ℂ)) ∧ Jn 9 (fun _ => 0) 0 ≤ _
  exact ⟨contDiff_const,by simp⟩

lemma mono (hu : NineBound h κ X u b) (he : b ≤ c) : NineBound h κ X u c :=
  fun φ hp f hf => ⟨(hu φ hp f hf).1,(hu φ hp f hf).2.trans
    (mul_le_mul_of_nonneg_right he (Volume.reg_pos ..).le)⟩

lemma times (hu : NineBound h κ X u b) (z : ℂ) : NineBound h κ X (z • u) (‖z‖*b) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  refine ⟨contDiff_const.mul hd,?_⟩
  change Jn 9 (fun t => z * along u φ f t) 0 ≤ _
  rw [Jn_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (norm_nonneg z)

lemma plus (hu : NineBound h κ X u b) (hv : NineBound h κ X v c) :
    NineBound h κ X (u+v) (b+c) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  obtain ⟨hd',hj'⟩ := hv φ hp f hf
  exact ⟨hd.add hd',(Jn_add_le hd hd' 0).trans (by rw [add_mul]; exact add_le_add hj hj')⟩

lemma minus (hu : NineBound h κ X u b) (hv : NineBound h κ X v c) :
    NineBound h κ X (u-v) (b+c) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  obtain ⟨hd',hj'⟩ := hv φ hp f hf
  exact ⟨hd.sub hd',(Jn_sub_le hd hd' 0).trans (by rw [add_mul]; exact add_le_add hj hj')⟩

lemma evaluate (hu : NineBound h κ X u b) (hh : 0 ≤ h)
    {φ : Sm} (hp : twistedField a φ) : ‖u φ‖ ≤ b * reg κ X φ := by
  have ht : twistedField a 0 := by intro x z; simp [DCutoff.eval]
  have ht' := (hu _ hp 0 ⟨ht,fun _ _ => by simpa⟩).2
  refine le_trans ?_ ht'
  simpa only [along,zero_smul,add_zero] using norm_le_Jn 9 (along u φ 0) 0

lemma summation {ι : Type*} {f : ι → Sm → ℂ} {w : ι → ℝ} (I : Finset ι)
    (hf : ∀ i ∈ I, NineBound h κ X (f i) (w i)) :
    NineBound h κ X (fun φ => ∑ i ∈ I, f i φ) (∑ i ∈ I, w i) := by
  intro φ hp d hd
  have ht (i) (hi : i ∈ I) := (hf i hi φ hp d hd).1
  refine ⟨ContDiff.sum ht,(Jn_sum_le I ht 0).trans ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun i hi => (hf i hi φ hp d hd).2

lemma product {ι : Type*} {f : ι → Sm → ℂ} {w : ι → ℝ} (I : Finset ι)
    (hf : ∀ i ∈ I, NineBound h κ X (f i) (w i)) (φ : Sm) (hp : twistedField a φ)
    (d : Sm) (hd : twistedField a d ∧ ∀ x : Volume.Grid, Volume.reduce a x ∈ X → C2 x d ≤ h) :
    ContDiff ℝ 9 (fun t : ℝ => ∏ i ∈ I, along (f i) φ d t) ∧
      Jn 9 (fun t => ∏ i ∈ I, along (f i) φ d t) 0 ≤
        ∏ i ∈ I, (w i * reg κ X φ) := by
  have ht (i) (hi : i ∈ I) := (hf i hi φ hp d hd).1
  exact ⟨contDiff_prod ht,(Jn_prod_le I ht 0).trans
    (prod_le_prod (fun _ _ => Jn_nonneg ..) fun i hi => (hf i hi φ hp d hd).2)⟩

variable [NeZero a]

lemma enlarge (hu : JetMass L h κ U b) (hbc : b ≤ c) : JetMass L h κ U c := by
  obtain ⟨w,hw,he,hj⟩ := hu
  exact ⟨w,hw,he.trans hbc,hj⟩

lemma reduce (hu : JetMass L h κ U b) {h' κ' : ℝ} (hh : h' ≤ h) (hk : κ ≤ κ') :
    JetMass L h' κ' U b := by
  obtain ⟨w,hw,he,hj⟩ := hu
  refine ⟨w,hw,he,fun X φ hp f hf => ?_⟩
  obtain ⟨hd,ht⟩ := hj X φ hp f ⟨hf.1,fun _ hx => (hf.2 _ hx).trans hh⟩
  exact ⟨hd,ht.trans (mul_le_mul_of_nonneg_left (reg_enlarge hk _ _) (hw X))⟩

lemma scale (hu : JetMass L h κ U b) (z : ℂ) : JetMass L h κ (z • U) (‖z‖*b) := by
  obtain ⟨w,hw,he,hj⟩ := hu
  refine ⟨fun X => ‖z‖*w X,fun X => mul_nonneg (norm_nonneg _) (hw X),?_,fun X => times (hj X) z⟩
  simpa only [mul_sum,mul_left_comm ‖z‖] using mul_le_mul_of_nonneg_left he (norm_nonneg z)

lemma add (hu : JetMass L h κ U b) (hv : JetMass L h κ V c) : JetMass L h κ (U+V) (b+c) := by
  obtain ⟨w,hw,he,hj⟩ := hu
  obtain ⟨w',hw',he',hj'⟩ := hv
  refine ⟨w+w',fun X => add_nonneg (hw X) (hw' X),?_,fun X => plus (hj X) (hj' X)⟩
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  exact add_le_add he he'

lemma sub (hu : JetMass L h κ U b) (hv : JetMass L h κ V c) : JetMass L h κ (U-V) (b+c) := by
  obtain ⟨w,hw,he,hj⟩ := hu
  obtain ⟨w',hw',he',hj'⟩ := hv
  refine ⟨w+w',fun X => add_nonneg (hw X) (hw' X),?_,fun X => minus (hj X) (hj' X)⟩
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  exact add_le_add he he'

lemma point {w : Volume.Pol a ℝ} (hL : 1 ≤ L) (hw : ∀ X, 0 ≤ w X)
    (he : (∑ X : Finset (Volume.Site a), ((L:ℝ)^5)^X.card * w X) ≤ b) (X) : w X ≤ b := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  refine le_trans ?_ ((single_le_sum (f := fun Y : Finset (Volume.Site a) =>
    ((L:ℝ)^5)^Y.card * w Y) (fun Y _ => mul_nonneg (by positivity) (hw Y)) (mem_univ X)).trans he)
  exact le_mul_of_one_le_left (hw X) (one_le_pow₀ (one_le_pow₀ h₁))

lemma size (hu : JetMass L h κ U b) (hL : 1 ≤ L) (hh : 0 ≤ h) (hl : Local U) :
    End.size κ b U := by
  obtain ⟨w,hw,he,hj⟩ := hu
  exact ⟨fun X => Volume.local_meas (hl X),fun X _ hφ =>
    evaluate (mono (hj X) (point hL hw he X)) hh hφ⟩

lemma control (hu : JetMass L h κ U b) (hL : 1 ≤ L) (hh : 0 ≤ h) (hl : Local U) :
    controlled κ U := by
  refine ⟨hl,b,?_,size hu hL hh hl⟩
  obtain ⟨w,hw,he,_⟩ := hu
  exact (hw ∅).trans (point hL hw he ∅)

lemma anchored {i : Volume.Site a} {w : Volume.Pol a ℝ}
    (hi : At i U) (hw : RootBound ((L:ℝ)^5) w b)
    (hj : ∀ X, NineBound h κ X (U X) (w X)) : JetMass L h κ U b := by
  refine ⟨fun X => if i ∈ X then w X else 0,fun X => ?_,?_,fun X => ?_⟩
  · dsimp only
    split <;> first | exact hw.nonneg X | exact le_rfl
  · have ht := hw.bound i
    simp only [Volume.rootSum,Finset.powerset_univ,Finset.sum_filter] at ht
    simp only [mul_ite,mul_zero]
    exact ht
  · dsimp only
    split
    · exact hj X
    rename_i hn
    rw [hi X hn]
    exact zero h κ X

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
