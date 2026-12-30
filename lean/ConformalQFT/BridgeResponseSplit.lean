import ConformalQFT.BridgeResponseTerm
import ConformalQFT.TwistBringFirst
import ConformalQFT.TwistBringSplit

/-! Split the integrand at its unique marked polymer and identify
the one-object contribution before extraction. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Cluster Polymer Extraction Reblock
open Volume (Adj At Slice Supported parent Activities Pol inNoise down children)
open Mesh.Quotient (insertNoise insert_at)
open Mesh.Quotient.Marks (Family objects footprint selectAt hitWeight split_product first_left)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  (γ : Measure Sm) (V : Activities (a*P.L)) {W : Activities (a*P.L)}
  {i : Volume.Site (a*P.L)} (hw : At i W) (j : Sm → ℂ) (φ : Sm)

def plain (φ : Sm) :=
  (portion A J y a φ).integrated γ (inNoise (L := P.L) ε φ V)

def marked (j : Sm → ℂ) (W : Activities (a*P.L)) (φ : Sm) :=
  (portion A J y a φ).integrated γ (inNoise (L := P.L) ε φ V + insertNoise P.L ε φ j W)

def direct (j : Sm → ℂ) (W : Activities (a*P.L)) : Activities a :=
  fun X φ => ∑ Y ∈ (univ : Finset (Finset (Volume.Site (a*P.L)))).filter
      (fun Y => Y.image (parent a P.L) = X),
    (∫ ζ, j ζ * W Y (down P.L ε φ + ζ) ∂γ) *
      ∏ x ∈ children P.L X \ Y, (portion A J y a φ).v x

lemma direct_one (W : Activities (a*P.L)) : direct A J y γ 1 W = principal A J y γ W := by
  funext X ψ
  simp only [direct,principal,Pi.one_apply,one_mul]

include hw in
lemma direct_at : At (parent a P.L i) (direct A J y γ j W) := by
  intro X hx
  funext ψ
  refine sum_eq_zero fun Y hY => ?_
  have h : i ∉ Y := fun h => hx (by
    rw [← (mem_filter.mp hY).2]; exact mem_image_of_mem _ h)
  simp only [hw Y h,Pi.zero_apply,mul_zero,integral_zero,zero_mul]

include hw in
lemma forward_at : At (parent a P.L i) (forward A J y γ V j W) := by
  intro X hx
  funext ψ
  exact (portion A J y a ψ).linear_at _ _ (insert_at hw _ _ j) X hx

include hw in
lemma marked_off (Y : Finset (Volume.Site a)) (hy : parent a P.L i ∉ Y) :
    marked A J y γ V j W φ Y = plain A J y γ V φ Y := by
  let U := inNoise (L := P.L) ε φ V
  have he : At i (U + insertNoise P.L ε φ j W - U) := by
    rw [add_sub_cancel_left]; exact insert_at hw _ _ _
  exact Volume.integrated_off (q := parent a P.L) (T' := Adj) (T := Adj)
    (v := (portion A J y a φ).v) (p := (portion A J y a φ).p) (Λ := univ)
    (E := fun f : Sm → ℂ => ∫ ζ, f ζ ∂γ) he hy

omit [NeZero a] [NeZero P.L] in
include hw in
lemma integrand_split {C : Family (a*P.L)} (ho : Ok Adj C) :
    let F := inNoise (L := P.L) ε φ V + insertNoise P.L ε φ j W
    (∏ Y ∈ C.toLeft, F Y) * (∏ x ∈ C.toRight, (portion A J y a φ).p x) =
      integrand A J y V 1 C φ +
        integrand A J y (selectAt i V W) (hitWeight i j) C φ := by
  intro F
  funext ζ
  let ψ := down P.L ε φ + ζ
  have ha : At i (fun Y => W Y ψ) := fun Y hy => congrFun (hw Y hy) ψ
  have he := split_product (j ζ) (fun Y => V Y ψ) (fun Y => W Y ψ) ha ho.1
  rw [sub_eq_iff_eq_add'] at he
  simp only [F,Pi.add_apply,Pi.mul_apply,Finset.prod_apply,integrand,Pi.one_apply,one_mul,
    factors,inNoise,insertNoise,hitWeight,selectAt,ite_apply,Pi.zero_apply]
  rw [he,add_mul,mul_assoc]

lemma plain_sum (X : Finset (Volume.Site a)) :
    Extraction.act Adj (cl (parent a P.L)) (objects _) (contribution A J y γ V 1 φ) X =
      plain A J y γ V φ X := by
  unfold plain Slice.integrated 𝒮 Extraction.act
  refine sum_congr rfl fun C _ => ?_
  simp only [wgt,contribution,integrand,Pi.one_apply,one_mul,factors,Pi.mul_apply,Finset.prod_apply,
    footprint,Extraction.wt,units,children]
  congr!

include hw in
lemma marked_sum
    (hi : ∀ C ⊆ objects (a*P.L), Ok Adj C → C.Nonempty →
      Integrable (integrand A J y V 1 C φ) γ ∧
      Integrable (integrand A J y (selectAt i V W) (hitWeight i j) C φ) γ)
    (X : Finset (Volume.Site a)) :
    Extraction.act Adj (cl (parent a P.L)) (objects _)
      (contribution A J y γ (selectAt i V W) (hitWeight i j) φ) X =
    marked A J y γ V j W φ X - plain A J y γ V φ X := by
  rw [← plain_sum A J y γ V φ X]
  unfold marked Slice.integrated 𝒮 Extraction.act
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun C hC => ?_
  by_cases ho : Ok Adj C
  · obtain ⟨hs,ht⟩ := mem_filter.mp (mem_filter.mp hC).1
    obtain ⟨h₁,h₂⟩ := hi C (mem_powerset.mp hs) ho ht.1
    have he := integrand_split A J y V hw j φ ho
    simp only [wgt,contribution,if_pos ho]
    rw [he,Pi.add_def,integral_add h₁ h₂,eq_sub_iff_add_eq,← add_mul,add_comm]
    unfold footprint Extraction.wt units children
    congr!
  simp only [wgt,contribution,if_neg ho,sub_zero]

lemma right_zero (x : Volume.Site (a*P.L)) :
    contribution A J y γ (selectAt i V W) (hitWeight i j) φ {Sum.inr x} = 0 := by
  have he : ({Sum.inr x} : Family (a*P.L)).toLeft = ∅ := by ext; simp
  simp [contribution,integrand,hitWeight,he,U]

include hw in
lemma left_single (Y : Finset (Volume.Site (a*P.L))) :
    contribution A J y γ (selectAt i V W) (hitWeight i j) φ {Sum.inl Y} =
      (∫ ζ, j ζ * W Y (down P.L ε φ + ζ) ∂γ) *
        ∏ x ∈ children P.L (Y.image (parent a P.L)) \ Y, (portion A J y a φ).v x := by
  let C : Family (a*P.L) := {Sum.inl Y}
  have hl : C.toLeft = {Y} := by ext; simp [C]
  have hr : C.toRight = ∅ := by ext; simp [C]
  have ho : Ok Adj C := by
    rw [Ok,hl,hr]
    refine ⟨fun _ hx _ hy hne => ?_,disjoint_empty_left _⟩
    exact (hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  have he : footprint a P.L C = Y.image (parent a P.L) := by
    rw [footprint,supp,show C = {Sum.inl Y} by rfl,singleton_biUnion]
    rfl
  have hu : U C.toLeft = Y := by rw [hl,U,singleton_biUnion]; rfl
  have hc : occ C = Y := by rw [occ,hu,hr,union_empty]
  have hj : integrand A J y (selectAt i V W) (hitWeight i j) C φ =
      fun ζ => j ζ * W Y (down P.L ε φ + ζ) := by
    funext ζ
    rw [integrand,hitWeight,hu,factors,hl,hr,prod_empty,mul_one,prod_singleton,inNoise,selectAt]
    by_cases h : i ∈ Y
    · rw [if_pos h,if_pos h]
    rw [if_neg h,Pi.zero_apply,zero_mul,hw Y h,Pi.zero_apply,mul_zero]
  rw [contribution,if_pos ho,he,hc,hj]

include hw in
theorem first_direct (hs : Supported W) (X : Finset (Volume.Site a)) :
    Mesh.Quotient.Marks.first (cl (parent a P.L)) (objects _)
      (contribution A J y γ (selectAt i V W) (hitWeight i j) φ) X =
      direct A J y γ j W X φ := by
  rw [first_left _ (right_zero A J y γ V j φ),direct]
  let H := fun Y => (∫ ζ, j ζ * W Y (down P.L ε φ + ζ) ∂γ) *
    ∏ x ∈ children P.L X \ Y, (portion A J y a φ).v x
  let s := (polys (univ : Finset (Volume.Site (a*P.L)))).filter (fun Y => Y.image (parent a P.L) = X)
  refine Eq.trans (b := ∑ Y ∈ s, H Y) (sum_congr rfl ?_) ?_
  · intro Y hy
    rw [left_single A J y γ V hw j φ Y,(mem_filter.mp hy).2]
  refine sum_subset (filter_subset_filter _ (subset_univ _)) ?_
  intro Y hy hn
  have h : ¬ Conn Adj Y := fun hh =>
    hn (mem_filter.mpr ⟨mem_polys.mpr ⟨subset_univ _,hh.1⟩,(mem_filter.mp hy).2⟩)
  simp [H,hs Y h]

end
end ConformalQFT.Lattice.Bridge.Response
