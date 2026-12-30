import ConformalPhi4.WardBoxIndependence
import ConformalPhi4.Volume.Off

/-! The finite-region identity with the unperiodized fluctuation law
and the prescribed vacuum counterterm. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.BoxStep
noncomputable section
open Flow Flow.FC Tiling Polymer Reblock Extraction Cluster Step Classical
set_option maxHeartbeats 1200000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {M : FluctuationLaw D} {X Y Z : Finset Blk} {x y : Blk} {ho : Odd L}

abbrev Pol := Finset Blk → Sm → ℂ

structure Slice (L : ℕ) where
  box : Finset Blk
  lev : ∀ x ∈ box, x.lev = 1
  v : Blk → ℂ
  p : Blk → Sm → ℂ
  F : Finset Blk → Blk → ℂ
  E : Blk → ℂ
  site : ∀ i, p i ∈ ringAt L {up (L := L) i}

namespace Slice
variable (s : Slice L) (μ : Measure Sm) (K k : Pol)

def fine (x : Blk) := Pi.constRingHom Sm ℂ (s.v x) + s.p x
def grouped := blockedWeight L (kids L s.box) s.v
def coarse (x : Blk) := (Complex.exp (s.E x))⁻¹ *
    newW s.grouped (fun W l => Complex.exp (s.F W l)) (SmA L s.box) x

def output := finiteStep L μ s.box s.v K s.p s.F s.E
def ordinary := gasOn (Tch L) (kids L s.box) s.fine K
def marked := Ins.insertOne (Tch L) (kids L s.box) s.fine K k
def change := s.output μ (K+k) - s.output μ K
def updated := Ins.insertOne (Tch L) s.box s.coarse (s.output μ K) (s.change μ K k)

def Admissible : Prop :=
  (∀ X, K X ∈ ringAt L (X.image (up (L := L)))) ∧
  ∀ V ∈ fams (Tch L) (kids L s.box), ∀ W ⊆ kids L s.box \ U V,
    Integrable ((∏ X ∈ V, K X) * ∏ i ∈ W, s.p i) μ

variable {s μ K k}

lemma change_at (s : Slice L) (μ : Measure Sm) (K : Pol) (h : Volume.At y k) :
    Volume.At (up (L := L) y) (s.change μ K k) := by
  have hh : Volume.At y (K+k-K) := by rwa [add_sub_cancel_left]
  intro X hx
  rw [change,Pi.sub_apply,sub_eq_zero,output,output]
  unfold finiteStep
  exact congrArg (_ * ·) (Volume.extr_off
    (Volume.integrated_off (q := up (L := L)) hh) hx)

include ho in
lemma Admissible.integral (h : s.Admissible M.P K) : Integrable (s.ordinary K) M.P := by
  have E := fluct M ho
  unfold ordinary gasOn
  refine E.int_sum _ _ fun V hV => ?_
  simp only [fine,prod_add,sum_mul]
  refine E.int_sum _ _ fun W _ => ?_
  rw [mul_assoc,mul_comm (∏ i ∈ _ \ W, s.p i),← map_prod]
  exact E.int_const _ (h.2 _ hV _ sdiff_subset)

include ho in
theorem unmarked (h : s.Admissible M.P K) :
    (∫ ζ, s.ordinary K ζ ∂M.P) =
      Complex.exp (∑ i ∈ s.box, s.E i) * gasOn (Tch L) s.box s.coarse (s.output M.P K) := by
  have hu := image_kids ho (i := 0) s.lev
  have he := rg_step (q := up (L := L)) (T := Tch L) (T' := Tch L) (tch_refl ho.pos)
    (fun _ _ => tch_symm) (fun _ _ => tch_symm) (fun _ _ => tch_mono (sub_up ho _) (sub_up ho _))
    (fluct M ho) s.v h.1 s.site (kids L s.box) h.2
    (f := fun W l => Complex.exp (s.F W l)) (fi := fun W l => Complex.exp (-s.F W l))
    (fun W l => by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero])
    (S := SmA L s.box) (fun _ hW => (mem_SmA.mp hW).2.1.1)
    (fun W hW => by rw [hu]; exact (mem_SmA.mp hW).1)
  rw [hu] at he
  rw [Complex.exp_sum]
  unfold output finiteStep
  simp only [hu]
  exact he.trans (Volume.gas_vacuum (tch_refl ho.pos) _ _ (fun l => Complex.exp (s.E l))
    (fun _ => Complex.exp_ne_zero _) _)

include ho in
theorem one (h : s.Admissible M.P K) (h' : s.Admissible M.P (K+k)) (hk : Volume.At y k) :
    (∫ ζ, s.marked K k ζ ∂M.P) = Complex.exp (∑ i ∈ s.box, s.E i) * s.updated M.P K k := by
  have he : s.marked K k = s.ordinary (K+k) - s.ordinary K := by
    rw [ordinary,ordinary,Volume.gas_add (tch_refl ho.pos) (fun _ _ => tch_symm) _ _ _ hk,
      add_sub_cancel_left]; rfl
  rw [he,Pi.sub_def,integral_sub (h'.integral (ho := ho)) (h.integral (ho := ho)),
      unmarked (ho := ho) h',unmarked (ho := ho) h,← mul_sub]
  exact congrArg (_ * ·) (Volume.gas_sub (tch_refl ho.pos) (fun _ _ => tch_symm) _ _
    (s.change_at M.P K hk))

end Slice
end
end ConformalPhi4.BMS.BoxStep
