import ConformalPhi4.UV.Marked.Readings
import ConformalPhi4.Volume.SeedRead
import ConformalPhi4.Volume.LimitBox

open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}
variable {n j r s d : ℕ} {u v : ℕ → Sm}
open BMS.Layers Polymer Extraction Ins
variable {B Y : Finset Blk}

def unitVal (L : ℕ) (B X : Finset Blk) (v : Blk → ℝ) (K : Finset Blk → ℝ) :=
  unitA (Tch L) X (fun x => Real.exp (-v x)) K B X

def markedUnit (H : Ready W w e) (O : Orbit P e) (f : Test) (r n : ℕ) (X : Finset Blk) :=
  unitVal P.L (blocks r) X (fun x => O.fineV n x (physicalShift H O n n f))
    (fun Y => O.kReal n Y (physicalShift H O n n f))

def otherUnit (A : D.Dynamics P e) (g μ : ℝ) (f : Test) (r n : ℕ) (X : Finset Blk) :=
  unitVal P.L (blocks r) X (fun x => refV A g μ n x (Limit.offset A n f))
    (fun Y => refK A g μ n Y (Limit.offset A n f))

lemma ref_unit (hc : A.Critical g μ) (hg : 0 < g) (f : Test) (r n : ℕ) (X : Finset Blk) :
    Limit.first A (blocks r) f (n,⟨(g,μ),hc,hg⟩) X 0 = (otherUnit A g μ f r n X : ℂ) := by
  let φ := Limit.offset A n f
  have hv (x) : Volume.plainV A g μ n φ x = Complex.exp (-(refV A g μ n x φ:ℂ)) := by
    unfold Volume.plainV Volume.evalData potentialAt
    rw [← Volume.quartic_eq,← Volume.massTerm_eq,Volume.potential_wc]; rfl
  change unitMark A g μ n (blocks r) X (0 + Limit.restrict A X φ) = _
  rw [zero_add,show unitMark A g μ n (blocks r) X (Limit.restrict A X φ) =
    Volume.evalData A (unitMark A g μ n (blocks r)) X φ from rfl,Volume.read_unit]
  simp only [hv,Volume.plainData,otherUnit,unitVal,unitA,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_prod,Complex.ofReal_exp,Complex.ofReal_neg,refK,Volume.bulk_real hc]
  rfl

lemma Pair.units (h : Pair O A g μ) (H : Ready W w e) (hf : BoundedTest R M f)
    (r : ℕ) (hx : Layer X) :
    Same (fun n => markedUnit H O f r n X) (fun n => otherUnit A g μ f r n X) := by
  have hs := h.samples H hf
  unfold markedUnit otherUnit unitVal unitA
  refine Same.sum _ fun C hc => Same.comp (f := fun p : ℝ × ℝ => p.1 * p.2)
    (Same.pair (Same.prod _ fun x hx' => ?_) (Same.prod _ fun Y _ => h.readK hs Y)) (by fun_prop)
  have hh : x ∈ X := by
    rw [← (mem_filter.mp hc).2]
    exact mem_union_left _ (mem_sdiff.mp hx').1
  exact (h.readV hs (hx x hh)).comp (f := fun z => Real.exp (-z)) (by fun_prop)

lemma lifted (n : ℕ) (hx : X ⊆ blocks s) : liftX n X ⊆ anchor n s := by
  rw [← lift_window]
  exact image_mono _ hx

lemma in_tiles (hb : Bk (boxes P.L j) n (anchor n s)) (hx : X ⊆ blocks s) :
    liftX n X ⊆ tiles P.L j n :=
  fun _ hz => mem_tl.mpr (Or.inr (hb.sub (lifted n hx hz)))

lemma local_K (H : Ready W w e) (O : Orbit P e) (hb : Bk (boxes P.L j) n (anchor n s))
    (hx : X ⊆ blocks s) (φ : Sm) :
    O.bulk.Kv (boxes P.L j) O.bulk.V n (liftX n X) φ = O.kReal n X (O.scale n φ) := by
  rw [Orbit.scale,← O.K_lift n (fun x he => blocks_layer s x (hx he))]
  have h := boxes_levels P.odd P.L180 j
  by_cases hc : Conn (Tch P.L) (liftX n X)
  · rw [Bulk.Kv_bulk O.isFlow (O.est H.unit) H.tree.s156.κ_nonneg H.tree.s156.p_nonneg
      H.rad h n _ hc ((Bulk.nb_mono (lifted n hx)).trans hb)]
    rfl
  rw [Bulk.Kv_conn h n _ hc,O.K_zero _ (by rintro ⟨_,_,hu⟩; exact hc hu.1)]

lemma unit_map (L : ℕ) (hl : 0 < L) (B X Λ : Finset Blk) (hX : liftX n X ⊆ Λ)
    (v v' : Blk → ℝ) (K K' : Finset Blk → ℝ)
    (hv : ∀ x ∈ X, v' (liftB n x) = v x) (hk : ∀ Y ⊆ X, K' (liftX n Y) = K Y) :
    unitA (Tch L) Λ v' K' (liftX n B) (liftX n X) = unitA (Tch L) X v K B X := by
  have hu (Λ B X : Finset Blk) (a : Blk → ℝ) (b : Finset Blk → ℝ) :
      ((unitA (Tch L) Λ a b B X:ℝ):ℂ) = unitA (Tch L) Λ (fun x => (a x:ℂ))
        (fun Y => (b Y:ℂ)) B X := by
    simp only [unitA,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
  apply Complex.ofReal_injective
  rw [hu,hu,Volume.unit_local hX]
  by_cases h : B ⊆ X
  · exact Volume.unit_image (inj n) (fun x _ y _ => touch hl n x y) h
      (fun _ hx => congrArg Complex.ofReal (hv _ hx)) (fun _ hy => congrArg Complex.ofReal (hk _ hy))
  have he : ¬ liftX n B ⊆ liftX n X := fun hb => h ((image_subset_image_iff (inj n)).mp hb)
  exact (by_contra fun hn => he (Volume.unit_contains hn)).trans
    (by_contra fun hn => h (Volume.unit_contains (Ne.symm hn)))

lemma in_unit (H : Ready W w e) (O : Orbit P e) (hb : Bk (boxes P.L j) n (anchor n s))
    (hx : X ⊆ blocks s) (f : Test) (r : ℕ) :
    first H O n j r f (liftX n X) 0 = markedUnit H O f r n X := by
  change O.bulk.unitF (boxes P.L j) O.bulk.V n (anchor n r) (liftX n X)
    (insertionShift H O n n f + 0) = _
  rw [add_zero,← lift_window,Bulk.unitF,markedUnit,unitVal]
  refine unit_map P.L P.odd.pos _ _ _ (in_tiles (P := P) hb hx) _ _ _ _ ?_ ?_
  · intro x hx'
    simp only [Bulk.Vv,ite_self]
    change Real.exp (-O.V (liftB n x) _) = _
    rw [O.V_lift n (blocks_layer s x (hx hx')),Orbit.scale]
    exact congrArg (fun φ => Real.exp (-O.fineV n x φ)) (lv_shift H O n f)
  intro Y hy
  rw [local_K H O hb (hy.trans hx)]
  exact congrArg (O.kReal n Y) (lv_shift H O n f)

end
end ConformalPhi4.Flow.FC.UV.Marked
