import ConformalPhi4.BMS.CubicAlgebra
import ConformalPhi4.BMS.AnalyticFluctuation

/-! 相容族中，商 `(f-g)/z³` 用无除法的乘积差公式延拓到零，故也可逐项积分。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.BMS.Order.Interpolation.Cubic
open Flow Flow.FC Tiling Classical Polymer Reblock Extraction Joint
open private Order.Line.fluct_prod from ConformalPhi4.BMS.AnalyticFluctuation
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

abbrev Family := ℂ → Sm → ℂ
abbrev disk : Set ℂ := Metric.ball 0 1

structure Dom (r : Sm → ℝ) (f : Family) : Prop where
  diff : ∀ ζ, Differentiable ℂ (fun z => f z ζ)
  meas : ∀ z, Measurable (f z)
  bound : ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ disk, ∀ ζ, ‖f z ζ‖ ≤ b * r ζ

namespace Dom
variable {r s : Sm → ℝ} {f g : Family}

lemma zero (r : Sm → ℝ) : Dom r (fun _ _ => 0) :=
  ⟨fun _ => differentiable_const _,fun _ => measurable_const,0,le_rfl,by simp⟩

lemma add (h : Dom r f) (k : Dom r g) : Dom r (fun z ζ => f z ζ + g z ζ) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  obtain ⟨c,hc,hg⟩ := k.bound
  refine ⟨fun ζ => (h.diff ζ).add (k.diff ζ), fun z => (h.meas z).add (k.meas z),
    b+c,add_nonneg hb hc,fun z hz ζ => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf z hz ζ) (hg z hz ζ))

lemma sub (h : Dom r f) (k : Dom r g) : Dom r (fun z ζ => f z ζ - g z ζ) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  obtain ⟨c,hc,hg⟩ := k.bound
  refine ⟨fun ζ => (h.diff ζ).sub (k.diff ζ), fun z => (h.meas z).sub (k.meas z),
    b+c,add_nonneg hb hc,fun z hz ζ => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf z hz ζ) (hg z hz ζ))

lemma mul (h : Dom r f) (k : Dom s g) : Dom (fun ζ => r ζ*s ζ) (fun z ζ => f z ζ * g z ζ) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  obtain ⟨c,hc,hg⟩ := k.bound
  refine ⟨fun ζ => (h.diff ζ).mul (k.diff ζ), fun z => (h.meas z).mul (k.meas z),
    b*c,mul_nonneg hb hc,fun z hz ζ => ?_⟩
  rw [norm_mul,mul_mul_mul_comm]
  exact mul_le_mul (hf z hz ζ) (hg z hz ζ) (norm_nonneg _) ((norm_nonneg _).trans (hf z hz ζ))

lemma times (h : Dom r f) (a : ℂ) : Dom r (fun z ζ => f z ζ * a) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  refine ⟨fun ζ => (h.diff ζ).mul_const a,fun z => (h.meas z).mul_const a,
    b*‖a‖,by positivity,fun z hz ζ => ?_⟩
  rw [norm_mul,mul_right_comm b]
  exact mul_le_mul_of_nonneg_right (hf z hz ζ) (norm_nonneg _)

lemma power (h : Dom r f) (j : ℕ) : Dom r (fun z ζ => z^j * f z ζ) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  refine ⟨fun ζ => (differentiable_id.pow j).mul (h.diff ζ),fun z => (h.meas z).const_mul _,
    b,hb,fun z hz ζ => ?_⟩
  rw [norm_mul,norm_pow]
  have hz' : ‖z‖ < 1 := by simpa [disk] using hz
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz'.le)).trans (hf z hz ζ)

lemma mono (h : Dom r f) (h₁ : ∀ ζ, r ζ ≤ s ζ) : Dom s f := by
  obtain ⟨b,hb,hf⟩ := h.bound
  exact ⟨h.diff,h.meas,b,hb,fun z hz ζ =>
    (hf z hz ζ).trans (mul_le_mul_of_nonneg_left (h₁ ζ) hb)⟩

lemma int {μ : Measure Sm} (h : Dom r f) (hr : Integrable r μ) {z} (hz : z ∈ disk) :
    Integrable (f z) μ := by
  obtain ⟨b,_,hf⟩ := h.bound
  exact (hr.const_mul b).mono' (h.meas z).aestronglyMeasurable (ae_of_all _ (hf z hz))

lemma average {μ : Measure Sm} (h : Dom r f) (hr : Integrable r μ) :
    DifferentiableAt ℂ (fun z => ∫ ζ, f z ζ ∂μ) 0 := by
  obtain ⟨b,_,hf⟩ := h.bound
  exact Line.integral_diff (U := disk) Metric.isOpen_ball (Metric.mem_ball_self one_pos)
    h.diff (fun z _ => h.meas z) (hr.const_mul b) hf
end Dom

structure Twin (r : Sm → ℝ) (f g : Family) (a : Sm → ℂ) : Prop where
  left : Dom r f
  right : Dom r g
  fst : ∀ ζ, f 0 ζ = 0
  snd : ∀ ζ, g 0 ζ = 0
  gap : ∃ w : Family, Dom r w ∧ w 0 = a ∧ ∀ z ζ, f z ζ - g z ζ = z^3 * w z ζ

namespace Twin
variable {r s : Sm → ℝ} {f g u v : Family} {a b : Sm → ℂ}

lemma same (h : Dom r f) (hf : ∀ ζ, f 0 ζ = 0) : Twin r f f 0 :=
  ⟨h,h,hf,hf,_,Dom.zero r,rfl,by simp⟩

lemma zero (r : Sm → ℝ) : Twin r (fun _ _ => 0) (fun _ _ => 0) 0 :=
  same (Dom.zero r) (fun _ => rfl)

lemma mul (h : Twin r f g a) (k : Twin s u v b) :
    Twin (fun ζ => r ζ * s ζ) (fun z ζ => f z ζ * u z ζ) (fun z ζ => g z ζ * v z ζ) 0 := by
  obtain ⟨w,hw,_,he⟩ := h.gap
  obtain ⟨t,ht,_,hd⟩ := k.gap
  refine ⟨h.left.mul k.left,h.right.mul k.right,by simp [h.fst],by simp [h.snd],
    _,(hw.mul k.left).add (h.right.mul ht),?_,fun z ζ => ?_⟩
  · funext ζ; simp [k.fst,h.snd]
  · linear_combination u z ζ * he z ζ + g z ζ * hd z ζ

lemma prod {ι : Type} {F G : ι → Family} {A : ι → Sm → ℂ} {R : ι → Sm → ℝ}
    (S : Finset ι) (hs : S.Nonempty) (hh : ∀ i ∈ S, Twin (R i) (F i) (G i) (A i)) :
    Twin (fun ζ => ∏ i ∈ S, R i ζ) (fun z ζ => ∏ i ∈ S, F i z ζ)
      (fun z ζ => ∏ i ∈ S, G i z ζ) (if S.card = 1 then ∑ i ∈ S, A i else 0) := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    obtain rfl|hne := S.eq_empty_or_nonempty
    · simpa using hh i (mem_insert_self ..)
    have hn : (insert i S).card ≠ 1 := by rw [card_insert_of_notMem hi]; have := card_pos.mpr hne; omega
    simp only [prod_insert hi,if_neg hn]
    exact (hh _ (mem_insert_self ..)).mul (ih hne fun j hj => hh j (mem_insert_of_mem hj))

lemma average {μ : Measure Sm} (h : Twin r f g a) (hr : Integrable r μ) :
    Pair (fun z => ∫ ζ, f z ζ ∂μ) (fun z => ∫ ζ, g z ζ ∂μ) 0 (∫ ζ, a ζ ∂μ) := by
  obtain ⟨w,hw,rfl,he⟩ := h.gap
  refine ⟨h.left.average hr,h.right.average hr,by simp [h.fst],by simp [h.snd],
    _,hw.average hr,rfl,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
  rw [← integral_sub (h.left.int hr hz) (h.right.int hr hz),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (he z))
end Twin

def regulator (σ : ℕ) (hσ : 2 ≤ σ) (κ α : ℝ) (X : Finset Blk) (ζ : Sm) :=
  fluctReg (3*κ) α (restrictSmooth σ hσ X ζ)

variable {σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {κ α : ℝ} {μ : Measure Sm}
  {K K' : ℂ → Finset Blk → Sm → ℂ} {p : ℂ → Blk → Sm → ℂ}
  {k : Finset Blk → Sm → ℂ}

private lemma single_ok (T : Blk → Blk → Prop) (i : Label) : Ok T {i} := by
  cases i with
  | inl X =>
    have hl : ({Sum.inl X} : Finset Label).toLeft = {X} := by ext; simp
    have hr : ({Sum.inl X} : Finset Label).toRight = ∅ := by ext; simp
    rw [Ok,hr,hl]
    exact ⟨fun _ h _ h' hn => False.elim
      (hn ((mem_singleton.mp h).trans (mem_singleton.mp h').symm)),disjoint_empty_left _⟩
  | inr l =>
    have hl : ({Sum.inr l} : Finset Label).toLeft = ∅ := by ext; simp
    rw [Ok,hl]; simp [Cluster.PW,U]

def firstSum (L : ℕ) (Λ : Finset Blk) (μ : Measure Sm) (w : Blk → ℂ)
    (k : Finset Blk → Sm → ℂ) (Y : Finset Blk) :=
  ∑ X ∈ (polys Λ).filter (fun X => X.image (up (L := L)) = Y),
    (∫ ζ, k X ζ ∂μ) * Extraction.wt w (units (up (L := L)) Λ Y \ X)

theorem fluct_pair (ho : Odd L) (hZ : ∀ x ∈ Z, x.lev = 1) (w : Blk → ℂ)
    (hK : ∀ X, Twin (regulator σ hσ κ α X) (fun z => K z X) (fun z => K' z X) (k X))
    (hp : ∀ l, Twin (regulator σ hσ κ α {l}) (fun z => p z l) (fun z => p z l) 0)
    (hi : ∀ X, (∀ x ∈ X, x.lev = 0) → Integrable (regulator σ hσ κ α X) μ)
    (Y : Finset Blk) :
    let Λ := kids L (nb Z)
    Pair (fun z => fluctStep L μ Λ w (K z) (p z) Y)
      (fun z => fluctStep L μ Λ w (K' z) (p z) Y) 0 (firstSum L Λ μ w k Y) := by
  intro Λ
  let q := up (L := L)
  let F : Label → Family := Sum.elim (fun X z => K z X) (fun l z => p z l)
  let G : Label → Family := Sum.elim (fun X z => K' z X) (fun l z => p z l)
  let a : Label → Sm → ℂ := Sum.elim k (fun _ => 0)
  let R := fun i => regulator σ hσ κ α (site i)
  have h (i) : Twin (R i) (F i) (G i) (a i) := by cases i; exact hK _; exact hp _
  let A := fun z => wgt q (Tch L) Λ (fun f : Sm → ℂ => ∫ ζ, f ζ ∂μ) w (K z) (p z)
  let B := fun z => wgt q (Tch L) Λ (fun f : Sm → ℂ => ∫ ζ, f ζ ∂μ) w (K' z) (p z)
  have hv (S : Finset Label) (hs : S ⊆ (polys Λ).disjSum Λ) (hn : S.Nonempty)
      (hc : Ok (Tch L) S) (hy : supp (cl q) S = Y) :
      Pair (fun z => A z S) (fun z => B z S) 0
        ((∫ ζ, (if S.card = 1 then ∑ i ∈ S, a i else 0) ζ ∂μ) *
          Extraction.wt w (units q Λ Y \ occ S)) := by
    have hX : ∀ x ∈ occ S, x.lev = 0 := by
      intro x hx
      apply kids_level ho (i := 0) (nb_lev hZ)
      rcases mem_union.mp hx with h₁|h₂
      · obtain ⟨X,hX,hx⟩ := mem_U.mp h₁
        exact (mem_polys.mp (inl_mem_disjSum.mp (hs (mem_toLeft.mp hX)))).1 hx
      · exact inr_mem_disjSum.mp (hs (mem_toRight.mp h₂))
    have hr : Integrable (fun ζ => ∏ i ∈ S, R i ζ) μ := by
      simp only [R,regulator,Order.Line.fluct_prod ho.pos hc]
      exact hi _ hX
    have he (f : Label → ℂ) :
        (∏ i ∈ S, f i) = (∏ X ∈ S.toLeft, f (.inl X)) * ∏ l ∈ S.toRight, f (.inr l) := by
      conv_lhs => rw [← toLeft_disjSum_toRight (u := S)]
      exact prod_disjSum ..
    have ht := ((Twin.prod S hn (fun i _ => h i)).average hr).mul
      (Pair.const (Extraction.wt w (units q Λ Y \ occ S)))
    simp only [he,zero_mul,add_zero] at ht
    simp only [A,B,wgt,if_pos hc,hy,Pi.mul_apply,prod_apply]
    exact ht
  let b (i : Label) := (∫ ζ, a i ζ ∂μ) * Extraction.wt w (units q Λ Y \ site i)
  have hsum : (∑ i ∈ ((polys Λ).disjSum Λ).filter (fun i => cl q i = Y), b i) =
      firstSum L Λ μ w k Y := by
    rw [sum_filter,sum_disjSum]
    have he : (∑ l ∈ Λ, if cl q (.inr l) = Y then b (.inr l) else 0) = 0 :=
      sum_eq_zero fun l _ => by split <;> simp [b,a]
    rw [he,add_zero]
    rw [firstSum,sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases hy : X.image q = Y
    · rw [if_pos (show cl q (.inl X) = Y from hy),if_pos hy]; rfl
    · rw [if_neg (show cl q (.inl X) ≠ Y from hy),if_neg hy]
  rw [← hsum]
  refine regroup (Tch L) (cl q) ((polys Λ).disjSum Λ) Y (F := A) (G := B) b ?_ ?_
  · intro i hi' he
    have hh := hv {i} (singleton_subset_iff.mpr hi') (singleton_nonempty _)
      (single_ok _ _) (by rw [supp,singleton_biUnion]; exact he)
    simpa only [card_singleton,if_true,sum_singleton,← sites,singleton_biUnion] using! hh
  · intro S hs hn hy hc
    by_cases hok : Ok (Tch L) S
    · simpa only [if_neg hc,Pi.zero_apply,integral_zero,zero_mul] using hv S hs hn.1 hok hy
    · simp only [A,B,wgt,if_neg hok]
      exact Pair.const 0

end
end ConformalPhi4.BMS.Order.Interpolation.Cubic
