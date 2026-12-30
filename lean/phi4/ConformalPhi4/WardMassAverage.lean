import ConformalPhi4.WardMassCell

/-! A one-shell Gaussian prediction integrated on the central block. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical FSp BMS.Reality BMS.Projection EndPoint BMS.Wick Volume
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {X : Finset Blk} {U : PairPlan P}
  (F : Dynamics.Frame A g m C B)
open Initial MobileSource BoxStep FluctuationLaw Joint Polymer Ins BMS.Spatial
variable {F} (G : Context F U) {T R M : ℝ} {r : ℕ} {f : Initial.Test} {x : R3}
    (hX : IsPoly P.L 0 X) (hf : TestAt x R M f) (hx : Δ₀ ∈ X)
    (hj : Located X (f ∘ euclid)) (hm : mass (f ∘ euclid) ≤ T)

def cellPrediction (A : D.Dynamics P ε) (f : Initial.Test) (n : ℕ) :=
  ∫ z in cb Δ₀, wick2 (missing A) (probeMean A f n (euclid z))

def squareAt (A : D.Dynamics P ε) (f : Initial.Test) (n : ℕ) (ζ : Sm) (z : E3) :=
  wick2 (variance₀ A) ((ζ : E3 → ℝ) z + (offset A n f : E3 → ℝ) z)

def squareMean (A : D.Dynamics P ε) (f : Initial.Test) (n : ℕ) (ζ : Sm) :=
  ∫ z in cb Δ₀, squareAt A f n ζ z

lemma square_meas (A : D.Dynamics P ε) (n : ℕ) (f : Initial.Test) :
    Measurable fun p : Sm × E3 => squareAt A f n p.1 p.2 :=
  ((joint_meas.add ((sm_cont (offset A n f)).measurable.comp measurable_snd)).pow_const
    (2:ℕ)).sub_const _

lemma squareMean_meas (A : D.Dynamics P ε) (n : ℕ) (f : Initial.Test) :
    Measurable (squareMean A f n) :=
  ((square_meas A n f).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (cb Δ₀))).measurable

lemma shifted_cell (A : D.Dynamics P ε) (n : ℕ) (f : Initial.Test) (ζ : Sm)
    {z : E3} (hz : z ∈ cb Δ₀) :
    evaluate ⟨Δ₀,hx⟩ z (shifted A X n f ζ) =
      (ζ : E3 → ℝ) z + (offset A n f : E3 → ℝ) z := by
  rw [shifted,eval_add _ _ _ (cb_sub_cube hz),evaluate,
    trace_restrictSmooth _ _ _ (cb_sub_cube hz),show (zeroIndex 2).val = 0 from rfl,pa_zero]

include hf hx in
lemma square_bound (A : D.Dynamics P ε) (n : ℕ) (ζ : Sm) {z : E3} (hz : z ∈ cb Δ₀) :
    |squareAt A f n ζ z| ≤ 10 * polyRadius A M X ζ^4 := by
  obtain ⟨hs,hk,hd⟩ := poly_radius hf A n X ζ
  unfold squareAt
  rw [← shifted_cell hx A n f ζ hz]
  exact scalar_bound (some .square) hs ((c_bound A).trans hk)
    ((trace_le_direction _ _ _ (cb_sub_cube hz)).trans hd)

include hf hx in
lemma squareMean_bound (A : D.Dynamics P ε) (n : ℕ) (ζ : Sm) :
    |squareMean A f n ζ| ≤ 10 * polyRadius A M X ζ^4 := by
  rw [squareMean,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 10 * polyRadius A M X ζ^4) (by simp [cb_vol]) (fun z hz => ?_)).trans_eq
    (by simp [Measure.real,cb_vol])
  rw [Real.norm_eq_abs]; exact square_bound hf hx A n ζ hz

include G hX hf hx hj hm in
lemma Context.predicted_mean (n : ℕ) :
    (∫ ζ, (Source.factor A.J.M.P (smearSource (f ∘ euclid)) 1 ζ : ℂ) *
      (squareMean A f n ζ : ℂ) ∂A.J.M.P) = (cellPrediction A f n:ℂ) := by
  have := A.J.M.probability
  let l := Source.factor A.J.M.P (smearSource (f ∘ euclid)) 1
  have hl : Measurable l := (factor_noise A.J.M hj.1 hm).meas
  obtain ⟨hi,_⟩ := G.density_moment hj hm hX
  have hu : Integrable (Function.uncurry fun ζ z => l ζ * squareAt A f n ζ z)
      (A.J.M.P.prod (volume.restrict (cb Δ₀))) := by
    refine ((hi.const_mul (10*momentPrice D U M)).comp_fst (volume.restrict (cb Δ₀))).mono'
      (((hl.comp measurable_fst).mul (square_meas A n f)).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cb_meas Δ₀))] with p hp
    change ‖l p.1 * squareAt A f n p.1 p.2‖ ≤
      10*momentPrice D U M * (|l p.1| * envelope A X p.1)
    rw [Real.norm_eq_abs,abs_mul]
    have hs := (poly_radius hf A n X p.1).1
    refine (mul_le_mul_of_nonneg_left ((square_bound hf hx A n p.1 hp).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hs (by decide : 4 ≤ (8:ℕ))).trans
        (G.eighth hX M p.1)) (by norm_num))) (abs_nonneg _)).trans_eq ?_
    ring
  simp only [← Complex.ofReal_mul,integral_complex_ofReal]
  apply congrArg Complex.ofReal
  unfold squareMean cellPrediction
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hu]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact (A.J.M.tilted_wick (L := P.L) (ε := ε) hj.1 z .square
    ((offset A n f : E3 → ℝ) z)).trans
    (congrArg₂ wick2 (missing_eq A) (mean_shift A f n z))

include F in
lemma cell_bare_at (n : ℕ) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    baseContact A g m n X (F.cellVector n .square).val X φ =
      meanPoly ⟨Δ₀,hx⟩ .square (variance₀ A) φ * Complex.exp (-potentialAt A g m n X φ) := by
  let v := (F.cellVector n .square).val
  have he (Z) : (A.representative v Z).toFun = cellData A g m n .square Z :=
    congrFun ((rep_eq v).trans (F.cell_eq n .square)) Z
  have hs (Z) (hz : Z ≠ {Δ₀}) : (A.representative v Z).toFun = fun _ => 0 :=
    (he Z).trans (cellData_off A g m n .square hz)
  have hmul : X \ {Δ₀} = X.erase Δ₀ := by ext; simp [and_comm]
  rw [← physical_product,baseContact,Fill.bare_single P.odd hx hs,if_pos rfl,hmul,
    ← mul_prod_erase X (BMS.Unit.cell _ φ) hx,← mul_assoc]
  refine congrArg (· * _) ?_
  rw [readSub,dif_pos (singleton_subset_iff.mpr hx),he,cellData_at,BMS.Unit.cell,dif_pos hx]
  refine congrArg (· * _) ?_
  unfold meanPoly
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas Δ₀)] with z hz
  rw [Wick.poly,Wick.poly,evaluate,evaluate,trace_restrictField _ _ _ _ (cb_sub_cube hz)]
  rfl

include F hf hx hX in
theorem cell_interaction (n : ℕ) (ζ : Sm) :
    ‖baseContact A g m n X (F.cellVector n .square).val X (shifted A X n f ζ) -
      (squareMean A f n ζ:ℂ)‖ ≤ fieldPrice P X.card * ε * polyRadius A M X ζ^8 := by
  obtain ⟨hs,hk,hd⟩ := poly_radius hf A n X ζ
  have hi := (exponential_error (by positivity) (potential_cap (F := F) hX n (shifted A X n f ζ)))
  rw [norm_neg] at hi
  have ht := hi.trans (mul_le_mul_of_nonneg_left (small_potential (F := F) n _ hs hk hd)
    (by positivity))
  have he : meanPoly ⟨Δ₀,hx⟩ .square (variance₀ A) (shifted A X n f ζ) = (squareMean A f n ζ:ℂ) := by
    rw [meanPoly,squareMean,← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (cb_meas Δ₀)] with z hz
    rw [Wick.poly,shifted_cell hx A n f ζ hz]; rfl
  rw [cell_bare_at (F := F) hx,he,← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (squareMean_bound hf hx A n ζ) ht (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold fieldPrice
  ring

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
