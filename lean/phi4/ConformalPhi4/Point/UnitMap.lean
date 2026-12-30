import ConformalPhi4.Point.UnitExpansion

/-! 带任意背景的单位收集。两个版本分别在无限格与实际环面上取值，
均沿每一个带根的插入方向仿射。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Polymer Extraction Ins Classical
open Point.Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a]
  {ι : Type} [DecidableEq ι] {s : Finset ι}
  {X B : Finset Blk} {y : Blk} {n : ℕ}

def attach (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) (K : Data A) : Data A :=
  fun X φ => Point.Labels.collect (Tch P.L) B
    (fun x => Complex.exp (-BMS.Unit.eval (EndPoint.potentialAt A g m n) φ {x}))
    (BMS.Unit.eval K φ) X

def contacts (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (w : ι → Data A) := Point.Labels.mixed (attach A g m n B) (A.bulkInput g m n) w

def siteAttach (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (B : Finset Blk) (K : Activities a) : Activities a :=
  fun X φ => Point.Labels.collect Adj (project a B) (siteWeight a A g m n φ) (atField K φ) X

def siteContacts (a : ℕ) [NeZero a] (A : D.Dynamics P ε) [NeZero P.L] (g m : ℝ) (n : ℕ)
    (B : Finset Blk) (w : ι → Activities a) :=
  Point.Labels.mixed (siteAttach a A g m n B) (torusK A g m n a) w

lemma attach_eq (g m : ℝ) (n : ℕ) (B : Finset Blk) (K : Family A) :
    attach A g m n B (values K) = BMS.Unit.mark P.L (A.physicalWeight g m n) K B := by
  funext X φ
  have he (x) : Complex.exp (-BMS.Unit.eval (EndPoint.potentialAt A g m n) φ {x}) =
      BMS.Unit.cell (A.physicalWeight g m n) φ x := by
    by_cases hx : x ∈ X
    · rw [BMS.Unit.eval,dif_pos (singleton_subset_iff.mpr hx),BMS.Unit.cell,dif_pos hx]; rfl
    rw [BMS.Unit.eval,dif_neg (mt singleton_subset_iff.mp hx),BMS.Unit.cell,dif_neg hx,neg_zero,
      Complex.exp_zero]
  rw [attach,Point.Labels.collect,funext he]
  exact (BMS.Unit.eval_mark (L := P.L) (K := K) (B := B) (v := A.physicalWeight g m n) φ (Subset.refl _)).symm.trans (by
    rw [BMS.Unit.eval,dif_pos (Subset.refl _)]; rfl)

lemma eval_anchor {v : Data A} (hv : ∀ X, y ∉ X → ∀ φ, v X φ = 0)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) : At y (BMS.Unit.eval v φ) := by
  intro Y hn
  rw [BMS.Unit.eval]
  split
  · exact hv _ hn _
  rfl

lemma eval_affine (K v : Data A) (z : ℂ) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    BMS.Unit.eval (K+z • v) φ = BMS.Unit.eval K φ + z • BMS.Unit.eval v φ := by
  funext Y
  simp only [Pi.add_apply,Pi.smul_apply,BMS.Unit.eval]
  split <;> simp

lemma attach_linear (K v : Data A) (hv : ∀ X, y ∉ X → ∀ φ, v X φ = 0)
    (g m : ℝ) (n : ℕ) (B : Finset Blk) (z : ℂ) :
    attach A g m n B (K+z • v) - attach A g m n B K =
      z • (attach A g m n B (K+v) - attach A g m n B K) := by
  funext X φ
  have h := eval_anchor (A := A) hv φ
  have he : BMS.Unit.eval (K+v) φ = BMS.Unit.eval K φ + BMS.Unit.eval v φ := by
    simpa using eval_affine K v 1 φ
  simp only [Pi.sub_apply,Pi.smul_apply,attach,eval_affine,he]
  exact congrFun (collect_scale (tch_refl P.odd.pos) (fun _ _ => tch_symm) B _
    (BMS.Unit.eval K φ) h z) X

lemma contacts_empty (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (w : ι → Data A) :
    contacts A g m n B w ∅ = EndPoint.unitMark A g m n B := by
  rw [contacts,Point.Labels.mixed,coeff_empty,corners,sum_empty,add_zero]
  rfl

lemma contacts_single (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (w : ι → Data A) (i : ι) (hv : ∀ X, y ∉ X → ∀ φ, w i X φ = 0) :
    contacts A g m n B w {i} = EndPoint.contact A g m n B (w i) := by
  rw [contacts,mixed_single]
  funext X φ
  have he : BMS.Unit.eval (A.bulkInput g m n + w i) φ =
      BMS.Unit.eval (A.bulkInput g m n) φ + BMS.Unit.eval (w i) φ := by
    simpa using eval_affine (A.bulkInput g m n) (w i) 1 φ
  simp only [Pi.sub_apply,attach,he,EndPoint.contact,Fill.join_eq subset_rfl]
  exact congrFun (collect_linear (tch_refl P.odd.pos) (fun _ _ => tch_symm) B _
    (BMS.Unit.eval (A.bulkInput g m n) φ) (eval_anchor (A := A) hv φ)) X

lemma attach_site_linear {K v : Activities a} {x : Site a} (hv : At x v)
    (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) (z : ℂ) :
    siteAttach a A g m n B (K+z • v) - siteAttach a A g m n B K =
      z • (siteAttach a A g m n B (K+v) - siteAttach a A g m n B K) := by
  funext X φ
  have hw : At x (atField v φ) := fun Y hn => congrFun (hv Y hn) φ
  exact congrFun (collect_scale adj_refl (fun _ _ => adj_symm) (project a B)
    (siteWeight a A g m n φ) (atField K φ) hw z) X

lemma siteContacts_at [NeZero P.L] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (B : Finset Blk) (w : ι → Activities a) (s : Finset ι) (φ : Sm) :
    atField (siteContacts a A g m n B w s) φ = unitPart Adj (project a B)
      (siteWeight a A g m n φ) (atField (torusK A g m n a) φ) (fun i => atField (w i) φ) s := by
  funext X
  simp only [atField,siteContacts,unitPart,Point.Labels.mixed,Point.Labels.coeff,
    Finset.sum_apply,Pi.smul_apply,siteAttach]
  refine sum_congr rfl fun t _ => ?_
  have he : atField (corners (torusK A g m n a) w t) φ =
      corners (atField (torusK A g m n a) φ) (fun i => atField (w i) φ) t := by
    ext Y; simp [atField,corners]
  rw [he]

end
end ConformalPhi4.Volume
