import ConformalPhi4.WardRealOrbit
import ConformalPhi4.WardWickSymmetry

/-! Centered subspaces for the actual odd and even coordinate maps. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open BMS.Reality FSp
open scoped ComplexConjugate

variable {δ : ℝ}

def physical (A : D.Dynamics P ε) (y : Blk) (δ : ℝ) : Submodule ℝ (A.V y) where
  carrier := {v | RealData v.val ∧ (∀ i, Mirror.Symmetric i v.val) ∧ Anchored.flip v = δ • v}
  zero_mem' := by
    refine ⟨fun _ _ => map_zero _,fun _ _ _ _ _ => rfl,?_⟩
    rw [map_zero,smul_zero]
  add_mem' := by
    rintro v w ⟨hv,hv',hv''⟩ ⟨hw,hw',hw''⟩
    refine ⟨fun X φ => ?_,fun i X φ ψ h => ?_,?_⟩
    · change conj (v.val X φ + w.val X φ) = _
      rw [map_add,hv,hw]; rfl
    · exact congrArg₂ (· + ·) (hv' i X φ ψ h) (hw' i X φ ψ h)
    · rw [map_add,hv'',hw'',smul_add]
  smul_mem' := by
    rintro c v ⟨hv,hv',hv''⟩
    refine ⟨fun X φ => ?_,fun i X φ ψ h => ?_,?_⟩
    · change conj (c • v.val X φ) = c • v.val X φ
      rw [Complex.real_smul,map_mul,Complex.conj_ofReal,hv]
    · exact congrArg (c • ·) (hv' i X φ ψ h)
    · rw [map_smul,hv'',smul_comm]

theorem physical_iff (v : A.V y) : v ∈ A.physical y δ ↔
    RealData v.val ∧ (∀ i, Mirror.Symmetric i v.val) ∧ Anchored.flip v = δ • v := Iff.rfl

theorem Operators.physical (H : A.Critical g m) (E : Operators A g m C B k y)
    (v : A.V y) (hv : v ∈ A.physical y δ) :
    E.free v ∈ A.physical (parentMark P.L y) δ := by
  obtain ⟨hr,hs,hp⟩ := (physical_iff v).mp hv
  refine ⟨E.real H v hr,(E.reflect H v hs).1,?_⟩
  rw [← (E.flip_comm H v).1,hp,map_smul]

lemma parent_origin (P : Plan N) : parentMark P.L Δ₀ = Δ₀ := by
  rw [parentMark,Projection.origin_parent P.odd]; rfl

def move {x y : Blk} (A : D.Dynamics P ε) (he : x = y) : A.V x →ₗ[ℝ] A.V y :=
  by subst y; exact LinearMap.id

lemma move_val {x y : Blk} (he : x = y) (v : A.V x) : (A.move he v).val = v.val := by
  subst y; rfl

lemma move_size {x y : Blk} (he : x = y) (v : A.V x) :
    Anchored.size (A.move he v) = Anchored.size v ∧
      Anchored.starNorm (A.move he v) = Anchored.starNorm v ∧ A.combined (A.move he v) = A.combined v := by
  subst y; exact ⟨rfl,rfl,rfl⟩

lemma move_mem {x y : Blk} (he : x = y) (v : A.V x) (hv : v ∈ A.physical x δ) :
    A.move he v ∈ A.physical y δ := by
  subst y; exact hv

def Operators.central (E : Operators A g m C B k Δ₀) : Module.End ℝ (A.V Δ₀) :=
  (A.move (parent_origin P)).comp E.free

theorem Operators.central_mem (H : A.Critical g m) (E : Operators A g m C B k Δ₀)
    {v : A.V Δ₀} (hv : v ∈ A.physical Δ₀ δ) : E.central v ∈ A.physical Δ₀ δ :=
  move_mem _ _ (E.physical H v hv)

theorem wick_mem {v : A.V Δ₀} (j : Wick.Power) (hv : v.val = wickData A g m k Δ₀ 0 j) :
    v ∈ A.physical Δ₀ j.sign := by
  refine ⟨?_,?_,?_⟩
  · rw [hv]; exact A.wick_real _ _ _ _ _ _
  · rw [hv]; exact Wick.symmetric _
  · apply Subtype.ext
    funext X φ
    rw [Anchored.flip_val,Submodule.coe_smul_of_tower,Pi.smul_apply,Pi.smul_apply,hv]
    exact Wick.parity _ Projection.origin_cube _ _ _

theorem Critical.unit_mem (H : A.Critical g m) {K : Family A}
    (hK : (fun X => (K X).toFun) = A.bulkInput g m k) {u : A.V Δ₀}
    (hu : u.val = BMS.Unit.mark P.L (A.physicalWeight g m k) K {Δ₀}) :
    u ∈ A.physical Δ₀ 1 := by
  refine ⟨?_,H.unit_reflect (fun i => ?_) hK hu,?_⟩
  · rw [hu]; exact H.unit_real hK
  · rw [Mirror.mirror,image_singleton,Mirror.reflect_origin]
  · rw [one_smul]
    exact (Anchored.even_iff _).mp (H.unit_even hK hu)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
