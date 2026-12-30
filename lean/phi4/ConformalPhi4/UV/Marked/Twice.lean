import ConformalPhi4.UV.Marked.Initial

/-! 在原噪声、原体流上提高调节子。只用放大参数下 B1
的纯涨落一项，故这一步也适用于内部胞腔。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Fld
attribute [local irreducible] Dg
variable {L i : ℕ} {F : Fld Sm L}

def doubleNoise (N : Noise F i) : Noise (twice F) i where
  C := N.C
  Ω := N.Ω
  P := N.P
  bs := N.bs
  nr := N.nr
  mem_nr := N.mem_nr
  ζ := N.ζ
  meas := N.meas
  indep := N.indep
  symm := N.symm
  supp := N.supp
  lev := N.lev
  range := N.range

lemma nice_double {X : Finset Blk} {a : Sm → ℝ} (h : F.Nice X a) : (twice F).Nice X a :=
  ⟨h.loc,h.meas,h.sm⟩

def doubleBulk (B : Bulk F) : Bulk (twice F) where
  N i := doubleNoise (B.N i)
  V := B.V
  Vt := B.Vt
  F0 := B.F0
  F1 := B.F1
  K := B.K
  nice_V x := nice_double (B.nice_V x)
  nice_Vt x := nice_double (B.nice_Vt x)
  nice_F1 W x := nice_double (B.nice_F1 W x)
  flow := B.flow

lemma double_flow {B : Bulk F} (h : B.IsFlow) : (doubleBulk B).IsFlow :=
  ⟨h.zero,h.succ⟩

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}

def Fluct (O : Orbit P e) :=
  ∀ i (X : Finset Blk), (∀ x ∈ X, x.lev = i) →
    let f := fun ζ => fluctReg (10*P.κ) (fluctuationStrength P.L e (10*P.κ'))
      (restrictSmooth O.S.par.σ (by change 2 ≤ (6:ℕ); decide) X ζ)
    Integrable f (O.law i) ∧ (∫ ζ, f ζ ∂O.law i) ≤ 2^X.card

lemma fluct_eventually (hp : ComparisonPlan P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, Fluct O := by
  obtain ⟨a,b,c,e,he,h⟩ := hp.enlarged
  filter_upwards [Ioc_mem_nhdsGT he] with ε hε O i X hx
  obtain ⟨_,hi,_,_,hb,_⟩ := (h ε hε _ O.S.coupling_range (O.J i).D (O.J i).M).regulator X i hx 0
  exact ⟨hi,hb⟩

def exponent (O : Orbit P e) (X : Finset Blk) (ζ : Sm) :=
  ∑ x ∈ X, (10 * O.fldO.Q x ζ + 10 * O.fldO.A x ζ)

lemma exponent_eq (O : Orbit P e) (X : Finset Blk) (hx : ∀ x ∈ X, x.lev = i) (ζ : Sm) :
    Real.exp (exponent O X ζ) =
      fluctReg (10*P.κ) (fluctuationStrength P.L e (10*P.κ'))
        (restrictSmooth O.S.par.σ (by change 2 ≤ (6:ℕ); decide) X (O.scale i ζ)) := by
  let φ := restrictSmooth O.S.par.σ (by change 2 ≤ (6:ℕ); decide) X (O.scale i ζ)
  have hq : P.κ * gradientEnergy φ = ∑ x ∈ X, O.fldO.Q x ζ := by
    apply Real.exp_injective
    rw [Real.exp_sum]
    exact largeReg_level O.S.par P.odd O.S.rg.hσ hx ζ
  have ha : O.S.par.α₀ * massEnergy φ = ∑ x ∈ X, O.fldO.A x ζ := by
    rw [show φ = restrictSmooth O.S.par.σ (by change 2 ≤ (6:ℕ); decide) X (O.scale i ζ) from rfl,
      massEnergy_restrictSmooth,mul_sum]
    exact sum_congr rfl fun x h => by simp only [Orbit.fldO,fld,hx x h]; rfl
  have he : fluctuationStrength P.L e (10*P.κ') = 10*O.S.par.α₀ := by
    rw [fluctuationStrength,mul_assoc]; rfl
  rw [exponent,sum_add_distrib,← mul_sum,← mul_sum,← hq,← ha,fluctReg,largeReg,← Real.exp_add,he]
  congr 1
  unfold φ
  ring

theorem Fluct.estimate (h : Fluct O) (i : ℕ) (X : Finset Blk) (hx : ∀ x ∈ X, x.lev = i) :
    let N := O.noise i
    let Y := X.biUnion N.nr
    let f := fun ω => Real.exp (exponent O X (N.fs Y ω))
    Integrable f N.P ∧ (∫ ω, f ω ∂N.P) ≤ 2^X.card := by
  let A := X.biUnion (O.noise i).nr
  let f (ζ : Sm) := fluctReg (10*P.κ) (fluctuationStrength P.L e (10*P.κ'))
    (restrictSmooth O.S.par.σ (by change 2 ≤ (6:ℕ); decide) X ζ)
  have he (ω : (O.noise i).Ω) :
      Real.exp (exponent O X ((O.noise i).fs A ω)) = f (O.full i ω) := by
    unfold f
    rw [O.full_restrict i ω A hx (fun x h => subset_biUnion_of_mem _ h),exponent_eq O X hx]
  have hh : Integrable f (O.law i) ∧ (∫ ζ, f ζ ∂O.law i) ≤ 2^X.card := h i X hx
  rw [O.law_eq] at hh
  have hm := (O.full_meas i).aemeasurable (μ := (O.noise i).P)
  have hb := hh.2
  rw [integral_map hm hh.1.aestronglyMeasurable] at hb
  have hi := (integrable_map_measure hh.1.aestronglyMeasurable hm).mp hh.1
  exact ⟨hi.congr (ae_of_all _ fun ω => (he ω).symm),
    (integral_congr_ae (ae_of_all _ he)).trans_le hb⟩

lemma shrunk (O : Orbit P e) {X : Finset Blk} (hx : ∀ x ∈ X, x.lev = i) (φ : Sm) :
    ∑ x ∈ X, 6 * O.fldO.Q x φ ≤
      ∑ z ∈ X.image (up (L := P.L)), (twice O.fldO).Q z φ / 2 := by
  have hh := O.regulator_le hx φ
  have he : P.κ * gradientEnergy (restrictSmooth O.S.par.σ (by change 2 ≤ (6:ℕ); decide) X (O.scale i φ)) =
      ∑ x ∈ X, O.fldO.Q x φ := by
    apply Real.exp_injective
    rw [Real.exp_sum]; exact largeReg_level O.S.par P.odd O.S.rg.hσ hx φ
  erw [largeReg,Real.exp_le_exp,mul_assoc,he,← sum_div] at hh
  simp only [twice,show ∀ a : ℝ, (a+a)/2=a from fun a => by ring,← mul_sum]
  linarith only [hh]

theorem Fluct.half (h : Fluct O) (i : ℕ) :
    (doubleNoise (O.noise i)).RegBound fun X φ =>
      2^X.card * Real.exp (∑ z ∈ X.image (up (L := P.L)), (twice O.fldO).Q z φ / 2) := by
  intro X hx φ
  let N := O.noise i
  let S := X.biUnion N.nr
  let F := twice O.fldO
  let b := Real.exp (∑ z ∈ X.image (up (L := P.L)), F.Q z φ / 2)
  have hb : 0 < b := Real.exp_pos _
  let f := fun ω => ∏ x ∈ X, F.Gh x (N.fs S ω) φ
  have hm : Measurable f := by
    simp only [f,prod_Gh]
    exact ((E_meas_left X φ).comp (N.fs_meas S)).exp
  have hp (ω) : 0 ≤ f ω := prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hu (ω) : f ω ≤ Real.exp (exponent O X (N.fs S ω)) * b := by
    simp only [f,Gh,← Real.exp_sum,b,← Real.exp_add,Real.exp_le_exp]
    refine le_trans ?_ (add_le_add le_rfl (shrunk O hx φ))
    rw [exponent,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    let ζ := N.fs S ω
    have hh : O.fldO.Q x (ζ+φ) ≤ 2*O.fldO.Q x ζ + 2*O.fldO.Q x φ :=
      q_add O.S.par P.odd x ζ φ
    simp only [F,twice]
    linarith only [hh,O.fldO.Q_nonneg x ζ,O.fldO.A_nonneg x ζ]
  obtain ⟨hi,hh⟩ := h.estimate i X hx
  have hv : Integrable f N.P := (hi.mul_const b).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (hp ω)).le.trans (hu ω))
  exact ⟨hv,(integral_mono hv (hi.mul_const b) hu).trans
    (by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hh hb.le)⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
