import ConformalQFT.TwistedAllowance
import ConformalQFT.TwistGain

/-! Normalize the mark by putting the reciprocal constant into the
source. The integrands do not change, even before integration. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Slice RootBound rootSum shortPart fluctCost
  fluctBudget smallCost loadFactor Local)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1750000
set_option maxRecDepth 6300
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance meshPotential
local instance (priority := high) scaleMarkEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {θ h κ b δ ρ : ℝ} {u w : Pol a ℝ}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {ha : Odd a}

omit [NeZero a] in
lemma smul_local {U : Activities a} (h : Local U) (z : ℂ) : Local (z • U) := by
  refine Volume.local_of_parametric _ ?_
  intro β _ v X hv
  exact (h.eval hv).const_mul z

lemma normalize {U : Activities (a*S.L)} {i : Volume.Site (a*S.L)} {j : Sm → ℂ}
    (hθ : 0 < θ) (hb : 0 < b) (hU : Local U) (hU' : Supported U) (hi : At i U)
    (hm : Measurable j)
    (hj : ∃ r, Volume.CubeBound (shell hs S k ha) r ∧ ∀ ζ, ‖j ζ‖ ≤ ρ*r ζ) :
    let W := ((θ/b:ℝ):ℂ) • U
    let J := ((b/θ:ℝ):ℂ) • j
    Local W ∧ Supported W ∧ At i W ∧ Measurable J ∧
    (∃ r, Volume.CubeBound (shell hs S k ha) r ∧ ∀ ζ, ‖J ζ‖ ≤ (b/θ*ρ)*r ζ) ∧
    forward hs S g m k ha J W = forward hs S g m k ha j U ∧
    direct hs S g m k ha J W = direct hs S g m k ha j U := by
  intro W J
  have e (Y) (ζ φ : Sm) : J ζ * W Y φ = j ζ * U Y φ := by
    simp only [J,W,Pi.smul_apply,smul_eq_mul,mul_mul_mul_comm _ (j ζ),← Complex.ofReal_mul]
    rw [show b/θ*(θ/b) = 1 by field_simp,Complex.ofReal_one,one_mul]
  refine ⟨smul_local hU _,?_,?_,measurable_const.mul hm,?_,?_,?_⟩
  · intro X hx; simp only [W,Pi.smul_apply,hU' X hx,smul_zero]
  · intro X hx; simp only [W,Pi.smul_apply,hi X hx,smul_zero]
  · obtain ⟨r,hr,he⟩ := hj
    refine ⟨r,hr,fun ζ => ?_⟩
    rw [show J ζ = ((b/θ:ℝ):ℂ) * j ζ from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (he ζ) (by positivity)
  · have ht (φ) : insertNoise S.L S.ε φ J W = insertNoise S.L S.ε φ j U :=
      funext fun _ => funext fun _ => e _ _ _
    funext X φ
    rw [forward,forward,ht]
  funext X φ
  simp only [direct,e]

lemma charge_mass {W : Activities (a*S.L)} {i : Volume.Site (a*S.L)} {j : Sm → ℂ}
    (hi : At i W) (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hρ : 0 ≤ ρ)
    (hw : RootBound ((S.L:ℝ)^5) w 1)
    (hj : ∀ X, JetBd h κ X (forward hs S g m k ha j W X - direct hs S g m k ha j W X)
        (δ*ρ*w X) ∧ JetBd h κ X (direct hs S g m k ha j W X) (2*ρ*w X)) :
    JetMass S.L (2*h) κ (forward hs S g m k ha j W - direct hs S g m k ha j W) (2^9*(δ*ρ)) ∧
      JetMass S.L (2*h) κ (direct hs S g m k ha j W) (2^9*(2*ρ)) ∧
      JetMass S.L (2*h) κ (forward hs S g m k ha j W) (3*2^9*ρ) := by
  have hd := direct_at hs k ha g m hi j
  have he : At (Volume.parent a S.L i) (forward hs S g m k ha j W - direct hs S g m k ha j W) :=
    fun X hx => by rw [Pi.sub_apply,hd X hx,forward_at hs hi j X hx,sub_zero]
  have h₁ := multiply_mass hw (mul_nonneg hδ.1.le hρ) he (fun X => (hj X).1)
  have h₂ := multiply_mass hw (mul_nonneg zero_le_two hρ) hd (fun X => (hj X).2)
  have h₃ := add h₁ h₂
  rw [sub_add_cancel] at h₃
  exact ⟨h₁,h₂,enlarge h₃ (by linarith only [mul_le_mul_of_nonneg_right hδ.2 hρ])⟩

lemma join_cost {W : Activities (a*S.L)} {i : Volume.Site (a*S.L)} {j : Sm → ℂ}
    (hθ : 0 < θ) (hb : 0 < b) (hi : At i W)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hρ : 0 ≤ ρ)
    (hw : RootBound ((S.L:ℝ)^5) w 1)
    (hj : ∀ X, JetBd h κ X (forward hs S g m k ha j W X - direct hs S g m k ha j W X)
        (δ*(b/θ*ρ)*w X) ∧ JetBd h κ X (direct hs S g m k ha j W X) (2*(b/θ*ρ)*w X)) :
    let T := 3*2^9/θ
    JetMass S.L (2*h) κ (forward hs S g m k ha j W - direct hs S g m k ha j W) (δ*T*ρ*b) ∧
      JetMass S.L (2*h) κ (direct hs S g m k ha j W) (T*ρ*b) ∧
      JetMass S.L (2*h) κ (forward hs S g m k ha j W) (T*ρ*b) := by
  obtain ⟨h₁,h₂,h₃⟩ := charge_mass hs hi hδ (show 0 ≤ b/θ*ρ by positivity) hw hj
  dsimp only
  refine ⟨enlarge h₁ ?_,enlarge h₂ ?_,enlarge h₃ (le_of_eq (by ring))⟩
  · have := hδ.1
    refine le_trans (b := 3 * (2^9*(δ*(b/θ*ρ)))) ?_ (le_of_eq (by ring))
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  refine le_trans (b := 2^9 * (3*(b/θ*ρ))) ?_ (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3) (by positivity)) (by positivity)

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
