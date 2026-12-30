import ConformalPhi4.WardBlockPair

/-! Identify the actual initial bulk derivative as a bare multiplier.
There is no volume limit in this calculation. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open Extraction
open Ward1 (NN v1)

def cellNN (Δ g m c : ℝ) (y : Blk) (φ : Sm) :=
  ∫ x in cb y, NN Δ g m c ((φ : E3 → ℝ) x)

def cellPair (D : DCutoff) (g m c : ℝ) (y : Blk) (φ : Sm) :=
  ∫ p : E3 × E3, pairWeight D y p * atPair (pairPoly g m c) p.1 p.2 φ

def cellDefect (D : DCutoff) (Δ g m c : ℝ) (y : Blk) (φ : Sm) :=
  cellNN Δ g m c y φ + cellPair D g m c y φ

def startMark (F : Dynamics.Frame A g m C B) (y : Blk) :=
  blockData A g m 0 y (initialTangent F.critical F.small)

lemma initial_dotK (F : Dynamics.Frame A g m C B) :
    dotK A g m 0 (initialTangent F.critical F.small) = initialPair A g m := by
  have he : dotR A (initialTangent F.critical F.small) = initialR F.critical F.small :=
    smul_inv_smul₀ A.S.rg.rp.ne' _
  funext X φ
  simp only [dotK,Pi.add_apply,he,dotQ,qChange,Dynamics.input,Critical.initial,localQ_zero_kernel,
    mul_zero,zero_mul,zero_add]
  rfl

lemma cell_initial (F : Dynamics.Frame A g m C B) (y : Blk) :
    cellInsertion A g m 0 y (initialTangent F.critical F.small) =
      BMS.Unit.pureWeight (dotCell A g m 0 (initialTangent F.critical F.small)) {y} := by
  obtain ⟨k,hk⟩ := F.critical.represents 0
  have hk' : values (A := A) k = A.bulkInput g m 0 := hk
  have hz : values (A := A) k = 0 := hk'.trans (bare_input A g m)
  have hc (v : ∀ i, BMS.Field A.S.rg.σ A.S.rg.hσ {i} → ℂ) :
      BMS.Unit.correction P.L v k {y} = 0 := by
    funext X φ
    refine sum_eq_zero fun S hS => ?_
    obtain ⟨Y,hY⟩ := (BMS.Unit.info hS).2.2
    have hzero : readSub k Y φ = 0 := by
      unfold readSub
      split
      · exact congrFun (congrFun hz Y) _
      rfl
    rw [prod_eq_zero hY hzero,zero_mul]
  have hp : BMS.Unit.pureWeight (hσ := A.S.rg.hσ) (fun _ _ => 0) {y} = 0 := by
    funext Y φ
    by_cases hy : y ∈ Y
    · simp [BMS.Unit.pureWeight,BMS.Unit.cell,hy]
    have h : Y ≠ {y} := fun e => hy (e.symm ▸ mem_singleton_self _)
    simp [BMS.Unit.pureWeight,h]
  rw [cellInsertion_eq hk',BMS.Unit.mark,BMS.Unit.mark,hc,hc,hp,add_zero,add_zero,sub_zero]

lemma startMark_support (F : Dynamics.Frame A g m C B) (hy : y.lev = 0) (h : ¬X ⊆ collar y) :
    startMark F y X = fun _ => 0 := by
  funext φ
  have h₁ : y ∈ X → IsPoly P.L 0 X → 2 < X.card :=
    fun hy hx => lt_of_not_ge fun hc => h (pair_region P.odd.pos y hx hy hc)
  have h₂ : X ≠ {y} := fun e => h (e.symm ▸ singleton_subset_iff.mpr (collar_self hy))
  · rw [startMark,blockData,cell_initial F,initial_dotK F,Pi.add_apply,Pi.add_apply,
      BMS.Unit.pureWeight,if_neg h₂,zero_add,share]
    split
    · next hY =>
      by_cases hx : IsPoly P.L 0 X
      · rw [initialPair_off A g m (h₁ hY hx),smul_zero]
      rw [initialPair,if_neg hx,smul_zero]
    rfl

lemma initial_local_eval (F : Dynamics.Frame A g m C B) (y : Blk) (φ : Sm) :
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ
    dotCell A g m 0 (initialTangent F.critical F.small) y ψ *
      Complex.exp (potentialAt A g m 0 {y} ψ) =
        (cellNN (scalingDimension ε) g m (variance₀ A) y φ:ℂ) := by
  intro ψ
  let x := initialTangent F.critical F.small
  have hM : dotM A x = (((3+ε)/2*m : ℝ):ℂ) :=
    congrArg Complex.ofReal (congrArg (fun z => z.2.1) (initial_physical F.critical F.small))
  have hG : dotG A x = ((ε*g:ℝ):ℂ) :=
    congrArg Complex.ofReal (congrArg Prod.fst (initial_physical F.critical F.small))
  change cellFactor _ _ _ ψ * (-potential Set.univ (dotG A x) (dotM A x) (variance₀ A) ψ) * _ = _
  erw [mul_comm (cellFactor ..),mul_assoc,cellFactor,potentialAt,← Complex.exp_add,neg_add_cancel,
    Complex.exp_zero,mul_one,hG,hM,potential,sum_eq_single_of_mem (Wick.anchor y) (mem_univ _)]
  swap
  · exact fun z _ hn => False.elim (hn (Subtype.ext (mem_singleton.mp z.property)))
  rw [Set.univ_inter,cellNN,← integral_complex_ofReal,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas y)] with z hz
  simp only [ψ,trace_restrictSmooth _ _ _ (cb_sub_cube hz),show (zeroIndex 2).val = 0 from rfl,
    pa_zero,NN,scalingDimension,wick2,wick4]
  push_cast
  ring

lemma initial_pair_eval (A : D.Dynamics P ε) (g m : ℝ) (y : Blk) (φ : Sm) (X : Finset Blk) :
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ X φ
    share A y (initialPair A g m) X ψ * Complex.exp (potentialAt A g m 0 X ψ) =
      (weightShare P.L y X (∫ p in tX X, halfShell D (p.1-p.2) *
        atPair (pairPoly g m (variance₀ A)) p.1 p.2 φ) : ℂ) := by
  intro ψ
  by_cases hy : y ∈ X
  swap
  · simp [share,weightShare,hy]
  by_cases hX : IsPoly P.L 0 X
  swap
  · simp [share,weightShare,hy,hX,initialPair]
  erw [share,if_pos hy,initialPair,if_pos hX,Complex.real_smul,mul_assoc,mul_assoc,
    ← Complex.exp_add,show -EndPoint.potentialAt A g m 0 X ψ + potentialAt A g m 0 X ψ = 0 from neg_add_cancel _,Complex.exp_zero,mul_one,weightShare,if_pos ⟨hy,hX⟩,
    Complex.ofReal_mul,← integral_complex_ofReal]
  apply congrArg (fun z : ℂ => ((X.card:ℝ)⁻¹:ℝ) * z)
  unfold ψ; rw [pair_smooth hX.2]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [atPair,pairPoly,Complex.ofReal_mul,mul_assoc]

lemma startMark_eval (F : Dynamics.Frame A g m C B) (hy : y.lev = 0) (φ : Sm) :
    observable A g m (collar y) (startMark F y) φ =
      (cellDefect D (scalingDimension ε) g m (variance₀ A) y φ : ℂ) := by
  let H : E3 × E3 → ℝ := fun p => atPair (pairPoly g m (variance₀ A)) p.1 p.2 φ
  have hc : Continuous H := (pair_cont ..).comp
    (((sm_cont φ).comp continuous_fst).prodMk ((sm_cont φ).comp continuous_snd))
  have hs (p) : H p.swap = H p := mul_comm .. 
  have hh := pair_partition P D hy hc hs
  unfold observable
  simp only [startMark,blockData,cell_initial F,initial_dotK F,Pi.add_apply,add_mul,
    sum_add_distrib,initial_pair_eval,cellDefect,Complex.ofReal_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_eq_single_of_mem {y} (mem_powerset.mpr (singleton_subset_iff.mpr (collar_self hy)))]
    · rw [BMS.Unit.pureWeight,if_pos rfl,prod_singleton,BMS.Unit.cell,dif_pos (mem_singleton_self _)]
      exact initial_local_eval F y φ
    intro Y _ hY
    simp only [BMS.Unit.pureWeight,if_neg hY,zero_mul]
  exact (Complex.ofReal_sum _ _).symm.trans (congrArg Complex.ofReal hh)

end
end ConformalPhi4.Limit
