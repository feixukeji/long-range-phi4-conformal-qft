import ConformalPhi4.WardMobilePieces

/-! Exact linear and bilinear forms defined by all remaining
integrations at a moving first anchor. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3900000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} (hy : y.lev = 0)
  (hj : Ward1.BC j) (ht : mass j ≤ T) {a : ℝ}
  (E : Operators A g m C B k y) (Q : MobileChange A g m k y j a)

def atTerminal (A : D.Dynamics P ε) {w : Finset Blk → ℂ} (hw : EndBound w) (hy : y.lev = 0) :
    RealAt A y →ₗ[ℝ] ℝ where
  toFun v := (terminalSum (A := A) w v.val.val).re
  map_add' v u := by
    simp only [terminalSum,Submodule.coe_add,Pi.add_apply,add_mul]
    rw [Summable.tsum_add (terminal_absolute hw hy v.val).1
      (terminal_absolute hw hy u.val).1,Complex.add_re]
  map_smul' a v := by
    simp only [terminalSum,Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,
      RingHom.id_apply,smul_eq_mul,mul_assoc]
    rw [tsum_mul_left,Complex.re_ofReal_mul]

variable (F)
def MobileChange.action : RealAt A y →ₗ[ℝ] RealAt A (parentMark P.L y) :=
  ((E.free + Q.map).comp (A.realSpace y).subtype).codRestrict _ fun v =>
    (A.realSpace _).add_mem (E.real F.critical v.val v.property) (Q.real v.val v.property)

lemma MobileChange.action_eq (v : RealAt A y) :
    (Q.action F E v).val.val = shellImage A g m k j v.val.val := by
  change (E.free v.val).val + (Q.map v.val).val = _
  rw [E.free_formula F.critical,Q.formula,map_sub,add_sub_cancel]
  rfl

def movingJoin (H : A.Critical g m) (M : MergeMap A g m k j y Δ₀ a) :
    RealAt A y →ₗ[ℝ] A.RealV →ₗ[ℝ] RealAt A (parentMark P.L y) :=
  let J (u : RealAt A y) (v : A.RealV) : RealAt A (parentMark P.L y) :=
    ⟨M.map u.val v.val,M.real H _ _ u.property v.property⟩
  LinearMap.mk₂ ℝ J
    (by intro u u' v; apply Subtype.ext; simp only [J,Submodule.coe_add,map_add,LinearMap.add_apply])
    (by intro c u v; apply Subtype.ext; simp only [J,Submodule.coe_smul_of_tower,map_smul,
      LinearMap.smul_apply])
    (by intro u v v'; apply Subtype.ext; simp only [J,Submodule.coe_add,map_add])
    (by intro c u v; apply Subtype.ext; simp only [J,Submodule.coe_smul_of_tower,map_smul])

lemma moving_join_eq (H : A.Critical g m) (M : MergeMap A g m k j y Δ₀ a)
    (w : RealAt A y) (v : A.RealV) :
    (movingJoin H M w v).val.val = toFineLayer P.L (merge A g m k j w.val.val v.val.val) :=
  M.formula _ _

private def pairStep {X Y Z : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (S : X →ₗ[ℝ] Z) (T : Module.End ℝ Y)
    (N : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (J : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (R : Z →ₗ[ℝ] ℝ) :
    X →ₗ[ℝ] Y →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => N (S u) (T v) + R (J u v))
    (by intros; simp [add_add_add_comm])
    (by intros; simp [mul_add])
    (by intros; simp [add_add_add_comm])
    (by intros; simp [mul_add])

variable {F}
include G hy hj ht in
theorem Context.mobile_forms (k l : ℕ) :
    ∃ R : RealAt A y →ₗ[ℝ] ℝ, ∃ N : RealAt A y →ₗ[ℝ] A.RealV →ₗ[ℝ] ℝ,
      (∀ u, R u = finalValue A g m k l j u.val.val) ∧
      ∀ u v, N u v = (pairRead A g m k l j u.val.val v.val.val).re := by
  induction l generalizing k y j with
  | zero =>
    refine ⟨atTerminal A (G.links.input.bound k) hy,
      EndPoint.next F.critical G.endSmall G.links.limits hy rfl k,fun _ => rfl,fun u v => ?_⟩
    rw [pairRead,endpointPair_eq]
    rfl
  | succ l ih =>
    have hj' := nextSource_BC (zero_lt_one.trans P.L1) (scalingDimension ε) hj
    obtain ⟨R,N',hR,hN⟩ := ih (y := parentMark P.L y) rfl hj' (next_bound A ht) (k+1)
    obtain ⟨_,_,ops⟩ := G.ops
    obtain ⟨E,_⟩ := ops.maps k y
    obtain ⟨Q⟩ := F.mobile_change G.ready.source hj ht hy k
    obtain ⟨M⟩ := G.ready.operator F.critical (y := Δ₀) hy rfl hj ht (Or.inl rfl) k
    refine ⟨R.comp (Q.action F E),pairStep (X := RealAt A y) (Y := A.RealV)
      (Z := RealAt A (parentMark P.L y)) (Q.action F E) (F.freeR k) N'
      (movingJoin F.critical M) R,fun u => ?_,fun u v => ?_⟩
    · rw [LinearMap.comp_apply,hR,Q.action_eq,finalValue,finalValue,propagate_first,
        show k+(l+1) = k+1+l by omega]
      rfl
    change N' (Q.action F E u) (F.freeR k v) + R (movingJoin F.critical M u v) = _
    simp only [hN,hR,moving_join_eq,Q.action_eq,F.free_formula,pairRead,Complex.add_re,
      finalValue,shellImage]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
