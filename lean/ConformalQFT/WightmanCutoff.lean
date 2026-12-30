import ConformalQFT.WightmanRegular
import Mathlib.Topology.TietzeExtension

/-! Local spectral cutoffs. Near a regular character select two bounded
operators giving the energy and the momentum in a fixed direction. After
the cutoff the translation formula is an entire operator exponential. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC WeakDual
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 1250000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : Set (Op H)} {T D : ℝ → bicomm s}

def Abelian (s : Set (Op H)) := ∀ a ∈ s, ∀ b ∈ s, a*b = b*a ∧ star a*b = b*star a

lemma gelfand_onto (h : Abelian s) (f : C(Characters s,ℂ)) :
    ∃ a : bicomm s, ∀ χ : Characters s, χ a = f χ := by
  let _ : CommRing (bicomm s) := { (inferInstance : Ring (bicomm s)) with
    mul_comm := comm_bicomm h }
  let _ : CommCStarAlgebra (bicomm s) := { }
  obtain ⟨a,ha⟩ := (gelfandTransform_bijective (bicomm s)).surjective f
  exact ⟨a,fun χ => DFunLike.congr_fun ha χ⟩

lemma eval_ext (h : Abelian s) {a b : bicomm s} (he : ∀ χ : Characters s, χ a = χ b) : a = b := by
  let _ : CommRing (bicomm s) := { (inferInstance : Ring (bicomm s)) with
    mul_comm := comm_bicomm h }
  let _ : CommCStarAlgebra (bicomm s) := { }
  exact (gelfandTransform_bijective (bicomm s)).injective (ContinuousMap.ext he)

lemma norm_of_eval_le (h : Abelian s) (a : bicomm s) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ χ : Characters s, ‖χ a‖ ≤ C) : ‖a.val‖ ≤ C := by
  let _ : CommRing (bicomm s) := { (inferInstance : Ring (bicomm s)) with
    mul_comm := comm_bicomm h }
  let _ : CommCStarAlgebra (bicomm s) := { }
  change ‖a‖ ≤ C
  rw [← (gelfandTransform_isometry (bicomm s)).norm_map_of_map_zero (map_zero _) a]
  exact (ContinuousMap.norm_le _ hC).mpr ha

lemma eval_exp (χ : Characters s) (a : bicomm s) :
    χ (NormedSpace.exp a) = Complex.exp (χ a) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) χ (map_continuous χ) a
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top ..)

def waveNum (T : ℝ → bicomm s) (χ : Characters s) := frequency (fun t => χ (T t))

private lemma continuous_patch {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {K : Set X} (hK : IsClosed K) {g : X → ℝ} (hg : ∀ x ∈ K, ContinuousAt g x) :
    ∃ f : C(X,ℝ), ∀ x ∈ K, f x = g x := by
  have h : ContinuousOn g K := fun x hx => (hg x hx).continuousWithinAt
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict g,h.domRestrict⟩
  exact ⟨f, fun x hx => DFunLike.congr_fun hf ⟨x,hx⟩⟩

def shiftedExp (A B : bicomm s) (u v : ℂ) :=
  NormedSpace.exp (u • A + v • B)

lemma eval_shiftedExp (χ : Characters s) (A B : bicomm s) (u v : ℂ) :
    χ (shiftedExp A B u v) = Complex.exp (u*χ A + v*χ B) := by
  rw [shiftedExp,eval_exp,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

def LocalFrequency (T : ℝ → bicomm s) (p : Characters s → ℝ) (χ : Characters s) :=
  ∀ᶠ ψ in 𝓝 χ, ContinuousAt p ψ ∧
    ∀ x : ℝ, ψ (T x) = Complex.exp ((p ψ * x : ℝ) * (Complex.I : ℂ))

lemma cutoff (hs : Abelian s) (hd : Heat D)
    {χ : Characters s} (hχ : χ ∈ regularHeat D) {p : Characters s → ℝ}
    (hχ' : LocalFrequency T p χ) :
    ∃ F A B : bicomm s, ‖F.val‖ ≤ 1 ∧ χ F = 1 ∧
      χ A = -(energy D χ : ℂ) ∧ χ B = (p χ : ℂ)*Complex.I ∧
      ∀ t ≥ (0:ℝ), ∀ x : ℝ, F * (D t * T x) = F * shiftedExp A B t x := by
  obtain ⟨K,hKn,hK,hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem ((regularHeat_open D).mem_nhds hχ) hχ')
  have hk := mem_of_mem_nhds hKn
  obtain ⟨a,ha⟩ := continuous_patch hK (g := energy D) fun _ hx =>
    continuous_energy (hsub hx).1
  obtain ⟨b,hb⟩ := continuous_patch hK (g := p) fun _ hx => (hsub hx).2.1
  obtain ⟨f,hf0,hf1,hf⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl (isClosed_singleton (x := χ))
    (show Disjoint (interior K)ᶜ {χ} by simpa using mem_interior_iff_mem_nhds.mpr hKn)
  obtain ⟨F,hF⟩ := gelfand_onto hs ⟨fun y => (f y:ℂ),by fun_prop⟩
  obtain ⟨A,hA⟩ := gelfand_onto hs ⟨fun y => -(a y:ℂ),by fun_prop⟩
  obtain ⟨B,hB⟩ := gelfand_onto hs ⟨fun y => (b y:ℂ)*Complex.I,by fun_prop⟩
  simp only [ContinuousMap.coe_mk] at hF hA hB
  refine ⟨F,A,B,norm_of_eval_le hs F zero_le_one ?_,?_,?_,?_,fun t h₀ x => eval_ext hs fun ψ => ?_⟩
  · intro ψ
    rw [hF,Complex.norm_real,Real.norm_of_nonneg (hf ψ).1]
    exact (hf ψ).2
  · rw [hF,show f χ = 1 from hf1 (mem_singleton χ),Complex.ofReal_one]
  · rw [hA,ha χ hk]
  · rw [hB,hb χ hk]
  · rw [map_mul,map_mul ψ F,map_mul,hF]
    by_cases hy : ψ ∈ K
    · rw [eval_shiftedExp,hA,hB,ha ψ hy,hb ψ hy,regularHeat_value hd (hsub hy).1 h₀,
         (hsub hy).2.2 x,Complex.ofReal_exp,← Complex.exp_add]
      simp only [Complex.ofReal_mul,Complex.ofReal_neg]
      ring_nf
    rw [show f ψ = 0 from hf0 (show ψ ∈ (interior K)ᶜ from fun hy' => hy (interior_subset hy')),
      Complex.ofReal_zero,zero_mul,zero_mul]

end
end ConformalQFT.Spacetime.Spectral
