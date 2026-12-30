import ConformalQFT.TwistedSeed

/-! Finite signed sources, including coincident points and the empty
source. Scaling acts on the evaluations and does not require smooth
densities. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Activities Local Sees At Carries Supported project block reg parent localRing
  regionAt nextRegion observe reduce_rep rep down)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option Elab.async false
local instance (priority := high) srcEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

def Located (B : Finset Blk) (x : R3) := ∃ b ∈ B, x.ofLp ∈ Flow.FC.cube b.pos

def Atomic (B : Finset Blk) (j : Sm → ℝ) (M : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → R3) (w : I → ℝ),
    (∀ i, w i ≠ 0 → Located B (x i)) ∧
    (∑ i, |w i|) ≤ M ∧ ∀ φ, j φ = ∑ i, w i * DCutoff.eval φ (x i)

def source (L : ℕ) (ε : ℝ) (j : Sm → ℝ) : ℕ → Sm → ℝ
  | 0 => j
  | n+1 => source L ε j n ∘ down L ε

def exponent (j : Sm → ℝ) (ζ : Sm) : ℂ := Real.exp (j ζ)

variable {B : Finset Blk} {j : Sm → ℝ} {M : ℝ} {L a : ℕ}

lemma cylinder_atomic {E : Finset Site} (b : E → ℝ)
    (h : ∀ z ∈ E, Located B (embed z)) : Atomic B (cylinder b) (∑ i, |b i|) :=
  ⟨E,inferInstance,fun i => embed i.val,b,fun i _ => h _ i.property,le_rfl,fun _ => rfl⟩

lemma pairing_atomic {H : ℕ} (hH : 0 < H) {f : R3 → ℝ}
    (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0)
    (hl : ∀ x, f x ≠ 0 → Located B x)
    (hm : (∑' z : Site, |f (point H z)|) / (H:ℝ)^3 ≤ M) :
    Atomic B (pairing H f) M := by
  refine ⟨Box (a*H),inferInstance,fun i => point H i.val,
    fun i => f (point H i.val) / (H:ℝ)^3,fun i hi => hl _ (left_ne_zero_of_mul
      (by rwa [← div_eq_mul_inv] : f (point H i.val) * ((H:ℝ)^3)⁻¹ ≠ 0)),?_,?_⟩
  · have h := Prefix.sum_box hH (f := fun x => |f x|) (a := a)
      (fun x hx => by rw [hf x hx,abs_zero]) (fun _ => 1)
    simp only [mul_one] at h
    simp only [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (H:ℝ)^3),← Finset.sum_div]
    rwa [h] at hm
  intro φ
  rw [pairing,Prefix.sum_box hH hf (fun z => DCutoff.eval φ (point H z)),Finset.sum_div]
  exact sum_congr rfl fun _ _ => (div_mul_eq_mul_div ..).symm

lemma Atomic.nonneg (hj : Atomic B j M) : 0 ≤ M := by
  obtain ⟨_,_,_,_,_,h,_⟩ := hj
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans h

lemma Atomic.meas (hj : Atomic B j M) : Measurable j := by
  obtain ⟨I,_,x,w,_,_,he⟩ := hj
  rw [funext he]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (Volume.eval_meas (x i))

lemma Atomic.add (hj : Atomic B j M) (φ ζ : Sm) : j (φ+ζ) = j φ + j ζ := by
  obtain ⟨I,_,x,w,_,_,he⟩ := hj
  rw [he,he,he,← sum_add_distrib]
  exact sum_congr rfl fun i _ => mul_add (w i) (DCutoff.eval φ (x i)) (DCutoff.eval ζ (x i))

lemma Atomic.move (hj : Atomic B j M) (ho : Odd L) (ε : ℝ) :
    Atomic (nextRegion L B) (j ∘ down L ε) ((L:ℝ)^(-scalingDimension ε) * M) := by
  obtain ⟨I,_,x,w,hx,hw,he⟩ := hj
  let c := (L:ℝ)^(-scalingDimension ε)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  refine ⟨I,inferInstance,fun i => (L:ℝ)⁻¹ • x i,fun i => c * w i,?_,?_,?_⟩
  · intro i hi
    obtain ⟨b,hb,ht⟩ := hx i (right_ne_zero_of_mul hi)
    exact ⟨_,mem_image_of_mem (blockAtLayer 0) (mem_image_of_mem (up (L := L)) hb),
      shrink_cube ho b ⟨_,ht,rfl⟩⟩
  · simp only [abs_mul,abs_of_nonneg hc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hw hc
  intro φ
  rw [Function.comp_apply,he]
  refine sum_congr rfl fun i _ => ?_
  change w i * (c * DCutoff.eval φ _) = _
  rw [mul_left_comm,← mul_assoc]
  rfl

lemma Atomic.iterate (hj : Atomic B j M) (ho : Odd L) (ε : ℝ) (i : ℕ) :
    Atomic (regionAt L B i) (source L ε j i) (((L:ℝ)^(-scalingDimension ε))^i * M) := by
  induction i with
  | zero => rw [pow_zero,one_mul]; exact hj
  | succ i ih => rw [Volume.regionAt_succ,source,pow_succ',mul_assoc]; exact ih.move ho ε

lemma Atomic.bound (hj : Atomic B j M) (φ : Sm) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, Located B x → |DCutoff.eval φ x| ≤ C) : |j φ| ≤ M*C := by
  obtain ⟨I,_,x,w,hx,hw,he⟩ := hj
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw hc))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  by_cases hi : w i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (h _ (hx i hi)) (abs_nonneg _)

lemma terminal_source {q : ℕ} [NeZero q] :
    ∃ D > (0:ℝ), ∀ {B j M}, Atomic B j M → ∀ φ, twistedField q φ →
      |j φ| ≤ (M * D) * ‖restrictSmooth 6 (by decide) (End.blocks q) φ‖ := by
  obtain ⟨D,hD,h⟩ := End.source_bound (q := q)
  refine ⟨D,hD,fun hj φ hφ => ?_⟩
  rw [mul_assoc]
  exact hj.bound φ (by positivity) (fun x _ => h φ hφ x)

lemma Atomic.observe {R : Set R3} (hj : Atomic B j M)
    (h : ∀ x, Located B x → x ∈ R) :
    Measurable[MeasurableSpace.comap (Volume.observe R) inferInstance] (exponent j) := by
  let _ : MeasurableSpace Sm := MeasurableSpace.comap (Volume.observe R) inferInstance
  have hm : Measurable (Volume.observe R) := Measurable.of_comap_le le_rfl
  obtain ⟨I,_,x,w,hx,_,he⟩ := hj
  refine Complex.continuous_ofReal.measurable.comp (Measurable.exp (show Measurable j from ?_))
  rw [funext he]
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hi : w i = 0
  · simp only [hi,zero_mul]; exact measurable_const
  exact measurable_const.mul ((measurable_pi_apply
    (⟨x i,h _ (hx i hi)⟩ : R)).comp hm)

lemma Atomic.localize [NeZero a] [NeZero L] (hj : Atomic B j M) (ho : Odd L)
    {W : Activities (a*L)} (hw : Carries W B) (Y : Finset (Volume.Site (a*L))) (hy : W Y ≠ 0) :
    exponent j ∈ localRing L (Y.image (parent a L)) := by
  refine (hj.observe (R := Volume.region L (Y.image (parent a L))) ?_).exists_eq_measurable_comp
  rintro z ⟨b,hb,hh⟩
  have hi : Volume.residue (a*L) b ∈ Y := by_contra fun hn => hy (hw b hb Y hn)
  refine ⟨(parentMark L b).pos,?_,Volume.inside_parent ho hh⟩
  change Volume.residue a (parentMark L b) ∈ _
  rw [Volume.residue_up]
  exact mem_image_of_mem _ hi

end
end ConformalQFT.Lattice.Mesh.Quotient
