import ConformalPhi4.Point.CellAmplitude

/-! §7 amplitude 的任意锚块版本。跨越粗格边界时一次列是若干
收集在不同小区域上的场。逐项留下收集前后的差，以备其他标记到达。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical FSp Volume BMS.Projection EndPoint Initial
set_option maxHeartbeats 3000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B a : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Frame A g μ C B} {n : ℕ} {y : Blk} {z : E3}

structure LinearSite (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (y : Blk) (z : E3) where
  lev : y.lev = 0
  inside : z ∈ cube y.pos
  mark : A.V y
  value : mark.val = wickData A g μ n y z .linear
  real : BMS.Reality.RealData mark.val
  odd : Parity A (-1) mark.val
  size : ε * Anchored.size mark ≤ vectorH P .linear
  ref : Anchored.starNorm mark ≤ vectorT P

theorem linear_site (F : Frame A g μ C B) (hy : y.lev = 0) (hz : z ∈ cube y.pos) (n : ℕ) :
    Nonempty (LinearSite A g μ n y z) := by
  obtain ⟨v,hv,hf,ht⟩ := F.critical.wick_input F.small.1.1 .linear hy hz n
  have hr : BMS.Reality.RealData v.val := by rw [hv]; exact wick_real _ _ _ _ _ _ _
  have hp : Parity A (-1) v.val := by
    rw [hv]
    intro X φ
    rw [wickData,Wick.parity y hz,Complex.real_smul]
    simp [Wick.Power.sign]
  exact ⟨⟨hy,hz,v,hv,hr,hp,hf,ht⟩⟩

/-- 一次系数和带锚余项。 -/
structure MovingState (s : LinearSite A g μ n y z) where
  amp : ℝ
  rest : A.V y
  real : BMS.Reality.RealData rest.val
  odd : Parity A (-1) rest.val

namespace MovingState
variable {s : LinearSite A g μ n y z} (v : MovingState s)
  {s' : LinearSite A g μ (n+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z)}

def value (v : MovingState s) := v.amp • s.mark + v.rest

lemma value_real : BMS.Reality.RealData v.value.val :=
  (A.realSpace y).add_mem ((A.realSpace y).smul_mem v.amp s.real) v.real

lemma value_odd : Parity A (-1) v.value.val := by
  intro X φ
  simp only [value,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    s.odd X φ,v.odd X φ,neg_one_mul,smul_neg,neg_add]

def start (s : LinearSite A g μ n y z) : MovingState s :=
  ⟨1,0,(A.realSpace y).zero_mem,fun _ _ => by simp⟩

lemma start_val (s : LinearSite A g μ n y z) : (start s).value = s.mark := by
  simp [start,value]

def coeff (v : MovingState s) (X : Finset Blk) := A.pointCoeff g μ n v.rest X

def adjustment (v : MovingState s) (s' : LinearSite A g μ (n+1) (parentMark P.L y)
    ((P.L:ℝ)⁻¹ • z)) : Data A :=
  ∑ X ∈ Flow.sm P.L y, v.coeff X •
    (contact A g μ (n+1) (Initial.nextRegion P.L X) s'.mark.val - s'.mark.val)

structure Step (v : MovingState s) (v' : MovingState s')
    (C B : ℝ) : Prop where
  costs : ∑ X ∈ Flow.sm P.L y, |v.coeff X| ≤ Wick.rate P.L ε .linear / 8 * A.combined v.rest
  scalar : v'.amp = Wick.rate P.L ε .linear * v.amp + ∑ X ∈ Flow.sm P.L y, v.coeff X
  bound : A.combined v'.rest ≤ columnPrice P C B .linear * ε * |v.amp| +
    pointLoss P B ε * A.combined v.rest
  exact_step : Frame.advance A g μ n 0 v.value.val = v'.value.val + v.adjustment s'

theorem step_exists (G : F.Context U) (wide : PointWide P)
    (s' : LinearSite A g μ (n+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z)) :
    ∃ w : MovingState s', v.Step w C B := by
  obtain ⟨_,_,ops⟩ := G.ops
  obtain ⟨E,_⟩ := ops.maps n y
  obtain ⟨p⟩ := F.critical.point_covers F.ready F.units F.small s.lev s.inside n
  obtain ⟨h₁,h₂,_,h₃,_⟩ := p.transition F.critical F.small s.lev v.real E F.large
    s.inside wide v.odd
  let b := Wick.rate P.L ε .linear
  let x := E.free s.mark - b • s'.mark
  let d := E.free v.rest - p.column v.rest
  have hx : A.combined x ≤ columnPrice P C B .linear * ε :=
    F.critical.wick_column .linear s.lev s.inside E s.value s'.value F.ready s.size s.ref s'.size
  have hx' : BMS.Reality.RealData x.val := (A.realSpace _).sub_mem
    (E.real F.critical _ s.real) ((A.realSpace _).smul_mem b s'.real)
  have hx'' : Parity A (-1) x.val := by
    have hp : Parity A (-1) (E.free s.mark).val := pure_free F.critical E s.mark (odd := true) s.odd
    intro X φ
    simp only [x,Submodule.coe_sub,Submodule.coe_smul_of_tower,Pi.sub_apply,Pi.smul_apply,
      hp X φ,s'.odd X φ,neg_one_mul,smul_neg,neg_sub_neg,neg_sub]
  let c := ∑ X ∈ Flow.sm P.L y, v.coeff X
  let w : MovingState s' := ⟨b*v.amp+c,v.amp • x+d,
    (A.realSpace _).add_mem ((A.realSpace _).smul_mem v.amp hx') h₁,by
      intro X φ
      simp only [d,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
        hx'' X φ,h₂ X φ,neg_one_mul,smul_neg,neg_add]⟩
  refine ⟨w,F.critical.point_scalar F.small s.lev wide n v.rest,rfl,?_,?_⟩
  · refine (combined_add _ _).trans (add_le_add ?_ h₃)
    rw [combined_smul,Real.norm_eq_abs,mul_comm |v.amp|]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have he : v.adjustment s' = (p.column v.rest).val - c • s'.mark.val := by
    unfold adjustment c coeff
    rw [p.column_val,Finset.sum_smul,← Finset.sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [s'.value,smul_sub]
  rw [he,Frame.advance,← E.free_formula F.critical]
  have h : E.free v.value = w.value + (p.column v.rest - c • s'.mark) := by
    unfold value w d x
    simp only [map_add,map_smul,add_smul,smul_sub,smul_smul,mul_comm b v.amp]
    abel
  rw [h,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower]

end MovingState
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
