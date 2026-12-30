import ConformalQFT.RadialGapAtoms

/-! Decompose the even projection without assuming reflection invariance.
Each mixed term belongs to at least one of two fixed subspaces. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics Dynamics.Frame FSp
open BMS.Projection BMS.Reality Classical
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
    {σ n L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {j : Fin 3}

def low (A : D.Dynamics P ε) (j : Fin 3) : Submodule ℝ A.RealV :=
  Submodule.span ℝ {v | Parity A 1 v.val.val ∧
    (Mirror.Symmetric 0 v.val.val ∨ Mirror.Symmetric j v.val.val)}

def forget (A : D.Dynamics P ε) : A.RealV →ₗ[ℝ] Data A :=
  { toFun := fun v => v.val.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def coarseLow (A : D.Dynamics P ε) (j : Fin 3) : Submodule ℝ (Data A) :=
  ((low A j).map (forget A)).comap (toFineLayer P.L)

local notation "Y" => up (L := P.L) Δ₀
local notation "Z" => ({Y} : Finset Blk)
local notation "s" => (P.L:ℝ)^(-scalingDimension ε)

def liftWord (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (a : Fin n → Spatial.Low) : Data A :=
  word _ _ Y (A.preG g m k) (A.preM g m k) ((A.J.D.C : Flow.E3 → ℝ) 0) a

lemma lift_mem (F : Dynamics.Frame A g m C B) (k : ℕ) (a : Fin n → Spatial.Low)
    (hn : Even n) (ha : (∀ l, (a l).val 0 = 0) ∨ (∀ l, (a l).val j = 0)) :
    liftWord A g m k a ∈ coarseLow A j := by
  obtain ⟨v,hv,hp⟩ := atom_real F k a hn
  refine ⟨v,Submodule.subset_span ⟨hp,?_⟩,?_⟩
  · rw [hv]
    exact ha.imp (fun h => word_symmetric 0 a h _ _ _) (fun h => word_symmetric j a h _ _ _)
  change v.val.val = toFineLayer P.L (liftWord A g m k a)
  rw [hv, liftWord, word_layer P.odd]
  rfl

def plain (n : ℕ) : Fin n → Spatial.Low := fun _ => zeroIndex 2
def mixed (i : Fin 3) : Fin 2 → Spatial.Low := ![zeroIndex 2, Spatial.first i]

lemma mixed_ok (hj : j ≠ 0) (i : Fin 3) :
    (∀ l, (mixed i l).val 0 = 0) ∨ (∀ l, (mixed i l).val j = 0) := by
  by_cases hi : i = 0
  · subst i
    right
    intro l
    fin_cases l <;> simp [mixed, zeroIndex, Spatial.first, Pi.single_eq_of_ne hj]
  left
  intro l
  fin_cases l <;> simp [mixed, zeroIndex, Spatial.first, Pi.single_eq_of_ne (Ne.symm hi)]

def piece (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.RealV) (X : Finset Blk) : Data A :=
  let f := A.averageData v.val X
  let V := A.fineV g m k X
  let u := Projection.residual f V
  let W := fun n => liftWord A g m k (plain n)
  (matchZero f V).re • W 0 +
    ((secondCoef u V).re * s^2) • W 2 +
    (∑ i, ((crossCoef 0 u V i).re * s^2 * (P.L:ℝ)⁻¹) • liftWord A g m k (mixed i)) +
    ((lastCoef V f).re * s^4) • W 4

lemma piece_mem (F : Dynamics.Frame A g m C B) (hj : j ≠ 0) (k : ℕ) (v : A.RealV)
    (X : Finset Blk) : piece A g m k v X ∈ coarseLow A j := by
  have hp (n : ℕ) (hn : Even n) : liftWord A g m k (plain n) ∈ coarseLow A j :=
    lift_mem F k _ hn (Or.inl (fun _ => rfl))
  let S := coarseLow A j
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ (hp 0 (by decide)))
    (S.smul_mem _ (hp 2 (by decide)))) (S.sum_mem fun i _ =>
      S.smul_mem _ (lift_mem F k _ (by decide) (mixed_ok hj i))))
    (S.smul_mem _ (hp 4 (by decide)))

lemma lift_here (g m : ℝ) (k : ℕ) (a : Fin n → Spatial.Low) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z) :
    liftWord A g m k a Z φ =
      (∏ i, (fieldTrace φ (Wick.anchor Y) (a i) 0 : ℂ)) *
        Complex.exp (-coarse P.L ε A.J.D.cov (A.input g m k).g (A.input g m k).m φ) := by
  rw [liftWord, word, dif_pos (Finset.mem_singleton_self _), if_pos rfl, ← A.next]
  rfl

lemma piece_here (g m : ℝ) (k : ℕ) (v : A.RealV) (X : Finset Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z) :
    let f := A.averageData v.val X
    let V := A.fineV g m k X
    let u := Projection.residual f V
    let x := valAt P.L ε φ
    piece A g m k v X Z φ =
      (matchZero f V + (secondCoef u V * x^2 +
        ∑ i, crossCoef 0 u V i * x * gradAt P.L ε φ i) + lastCoef V f * x^4) *
      Complex.exp (-coarse P.L ε A.J.D.cov (A.input g m k).g (A.input g m k).m φ) := by
  have hr := A.input_real g m k
  have hw : RealData (fun X => A.representative v.val X) := by rw [rep_eq]; exact v.property
  have hf : RealData (A.averageData v.val) := Reality.average hw A.J.M.P
  have ht : RealData (A.fineV g m k) := fun _ _ => potential_real
    (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1) _ _ _
  have hu := residual_real (hf X) (ht X)
  have h₀ := Complex.conj_eq_iff_re.mp (match_real (hf X) (ht X))
  have h₂ := Complex.conj_eq_iff_re.mp (second_real hu (ht X))
  have h₄ := Complex.conj_eq_iff_re.mp (last_real (hf X) (ht X))
  have hx (i) := Complex.conj_eq_iff_re.mp (cross_real hu (ht X) 0 i)
  dsimp only [piece]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
    lift_here (A := A), Complex.ofReal_mul, Complex.ofReal_pow, h₀,h₂,h₄,hx,
    plain, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_mul,
    valAt, gradAt, Fin.prod_univ_two, mixed, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [add_mul, Finset.sum_mul]
  congr 1
  · rw [← add_assoc]
    congr 1
    · ring
    exact Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma piece_off (g m : ℝ) (k : ℕ) (v : A.RealV) {W : Finset Blk} (hw : W ≠ Z) :
    piece A g m k v X W = fun _ => 0 := by
  funext φ
  simp only [piece, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, liftWord, word_off _ _ _ _ hw,
    smul_zero, Finset.sum_const_zero, add_zero]

theorem decomposition (g m : ℝ) (k : ℕ) (v : A.RealV) :
    A.partTwo g m k v.val = ∑ X ∈ sm P.L Δ₀, piece A g m k v X := by
  unfold partTwo evenPart
  refine data_eq_single (X := Z) ?_ (fun _ => center_off P.odd P.L180 _ _ _ _ _) ?_
  · intro φ
    rw [center_row P.odd P.L180, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun X hx => ?_
    rw [piece_here]
    exact even_removed P.odd P.L180 ε A.J.D.cov _ _ A.J.M.P _ φ hx
  intro W hw
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun X _ => piece_off g m k v hw

theorem projected_low (F : Dynamics.Frame A g m C B) (hj : j ≠ 0) (k : ℕ) (v : A.RealV) :
    ∃ w ∈ low A j, w.val.val = toFineLayer P.L (A.partTwo g m k v.val) := by
  show A.partTwo g m k v.val ∈ coarseLow A j
  rw [decomposition]
  exact (coarseLow A j).sum_mem fun _ _ => piece_mem F hj k v _

end
end ConformalQFT.Radial.Mark
