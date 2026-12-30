import ConformalPhi4.WardConstantInterface

/-! The projected sequence, with any starting scale, source size and
initial split. The constants are uniform in that starting scale. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp
namespace Frame
variable (F : Frame A g m C B)
local notation "OddZ" => A.Center (-1)
local notation "EvenZ" => A.Center 1
local notation "U" => A.V Δ₀
open Abstract

section General
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K J S e T s r b : ℝ}

def startProjection (layer : ℕ → Layer X) (step : ∀ i : ℕ,
    Transport (layer i) (layer (i+1)) K J S e (T*s^i))
    (part : ∀ i, ConstantPart (step i) r (r*s))
    (he : ∀ i w, ‖(layer i).even w‖ ≤ ‖w‖) (hu : ∀ i, ‖(layer i).unit‖ ≤ b)
    (c₀ : ℝ) (w₀ : X) :
    Abstract.Projection X K J S e T s r b :=
  let p : ℕ → ℝ × X := Nat.rec (c₀,w₀) fun i z =>
    (z.1 + (part i).scalar z.2,(part i).rest z.2 + (step i).change (z.1 • (layer i).unit + z.2))
  ⟨layer,he,hu,step,part,fun i => (p i).2,fun i => (p i).1,fun _ => rfl,fun _ => rfl⟩

end General

lemma even_contract (v : A.RealV) :
    Anchored.size (A.realEven v).val ≤ Anchored.size v.val := by
  rw [realEven_apply,Anchored.even_apply,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [map_add_le_add Anchored.size v.val (Anchored.flip v.val),Anchored.flip_size_le v.val]

lemma unit_bound (i : ℕ) : Anchored.size (F.unitR i).val ≤ (P.L:ℝ)^5 * (2 + 2^8 * 2) := by
  obtain ⟨K,hK,hu⟩ := F.exact_unit i
  have hx := Wick.single_poly P.L (y := Δ₀) (i := 0) rfl
  obtain ⟨v,t,hv,ht,hf,_⟩ := F.critical.unit_estimate F.ready.2.2 F.units hx
    (by simp) (mem_singleton_self _) hK
  have heq : (F.unitR i).val = v := Subtype.ext (hu.trans hv.symm)
  have hw : polymerWeight P.L 0 {Δ₀} = ENNReal.ofReal ((P.L:ℝ)^5) := by simp [polymerWeight]
  have ht' : Anchored.size t ≤ (P.L:ℝ)^5 * 2 := by
    have h := BMS.Unit.pure_cost (L := P.L) (F.critical.physical_good F.ready.2.2 i hx)
      A.radius_pos.le (.inl rfl) (q := some P.κ) (by simpa using P.κp.le)
    rw [hw,card_singleton,pow_one] at h
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [Anchored.size_eq,ht,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
    exact h
  have h₁ : 432*unitField P ε ≤ 2 := by linarith only [F.units.1]
  have h₂ : Anchored.size (v-t) ≤ (P.L:ℝ)^5 * (2^8*2) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity)]
    unfold unitCost at hf
    rw [hw] at hf
    exact hf.trans (mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ (by positivity))) zero_le)
  rw [heq,show v = t+(v-t) by abel,mul_add]
  exact (map_add_le_add _ _ _).trans (add_le_add ht' h₂)

def projection (hc : SmallScalar P B ε) (n : ℕ) {K J S T : ℝ} (hJ : scalarPrice P ≤ J) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    let s := Abstract.shell P.L (scalingDimension ε)
    let r := Abstract.rate P.L (scalingDimension ε)
    ∀ (l : ℕ → Layer A.RealV)
      (step : ∀ i : ℕ, Transport (l i) (l (i+1)) K J S ε (T*s^i)),
      (∀ i, (l i).star = realStar A) → (∀ i, (l i).even = A.realEven) →
      (∀ i, (l i).unit = F.unitR (n+i)) → (∀ i, (step i).free = F.freeR (n+i)) →
      ℝ → A.RealV → Abstract.Projection A.RealV K J S ε T s r ((P.L:ℝ)^5 * (2+2^8*2)) := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  intro s r l step hs he hu hf c₀ w₀
  refine startProjection l step (fun i => F.constantPart hc (n+i) (step i)
    (hs i) (hs (i+1)) (he i) (he (i+1)) (hf i) (hu (i+1)) hJ) ?_ ?_ c₀ w₀
  · intro i v
    rw [he]
    exact even_contract v
  · intro i
    rw [hu]
    exact F.unit_bound (n+i)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
