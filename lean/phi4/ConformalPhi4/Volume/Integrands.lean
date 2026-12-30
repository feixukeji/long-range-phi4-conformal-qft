import ConformalPhi4.Volume.PairSum
import ConformalPhi4.Volume.LineFormula

/-! One shell of each of the three integrands. All terms use the same
vacuum and, for the marked terms, the same half-variance. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Tiling Polymer Extraction Ins Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {j : E3 → ℝ} {φ : Sm} {x y : Site (a*P.L)} {w w' : Activities (a*P.L)}

def atField {a : ℕ} (K : Activities a) (φ : Sm) := fun X => K X φ

lemma Z_eval (v : Site a → Sm → ℂ) (K : Activities a) (ζ : Sm) :
    Z v K ζ = Z (fun x => v x ζ) (atField K ζ) := by
  simp only [Z,gasOn,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,atField]

lemma mark_eval (v : Site a → Sm → ℂ) (K w : Activities a) (ζ : Sm) :
    Marked v K w ζ = Marked (fun x => v x ζ) (atField K ζ) (atField w ζ) := by
  simp only [Marked,insertOne,gOut,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,atField]

lemma pair_eval (v : Site a → Sm → ℂ) (K w w' : Activities a) (ζ : Sm) :
    Pair v K w w' ζ = Pair (fun x => v x ζ) (atField K ζ) (atField w ζ) (atField w' ζ) := by
  simp only [Pair,insertTwo,gOut,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,atField]

def density₀ (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) :=
  Z (siteWeight a A g m n φ) (atField (torusK A g m n a) φ)

def density₁ (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (j : E3 → ℝ) (w : Activities a) (φ : Sm) :=
  Complex.exp (smearSource j φ : ℂ) *
    Marked (siteWeight a A g m n φ) (atField (torusK A g m n a) φ) (atField w φ)

def density₂ (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (j : E3 → ℝ) (w w' : Activities a) (φ : Sm) :=
  Complex.exp (smearSource j φ : ℂ) *
    Pair (siteWeight a A g m n φ) (atField (torusK A g m n a) φ) (atField w φ) (atField w' φ)

def vacuum (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :=
  (actual a A g m n 0).total

def gain (a : ℕ) (A : D.Dynamics P ε) (j : E3 → ℝ) :=
  Complex.exp ((Var[smearSource j;lawAt A a] : ℂ)/2)

omit [NeZero P.L] in
lemma vacuum_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) :
    (actual a A g m n φ).total = vacuum a A g m n := by
  simp only [vacuum,Slice.total,Slice.vac,actual,Slice.initial]

omit [NeZero a] [NeZero P.L] in
lemma fine_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ ζ : Sm) :
    (fun x => (actual a A g m n φ).fine x ζ) =
      siteWeight (a*P.L) A g m n (down P.L ε φ + ζ) :=
  funext fun _ => Slice.initial_fine _ _

lemma normalized_zero (γ : Measure Sm) (ζ : Sm) : normalized γ 0 ζ = 1 := by
  have hz : smearSource 0 = 0 := by ext; simp [smearSource]
  simp [normalized,hz,variance,evariance]

omit [NeZero a] [NeZero P.L] in
lemma weighted_zero (A : D.Dynamics P ε) (φ : Sm) (w : Activities (a*P.L)) :
    weighted A a 0 φ w = inNoise (L := P.L) ε φ w := by
  funext X ζ; simp [weighted,normalized_zero]

lemma output_eval (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) :
    (actual a A g m n φ).output (lawAt A a) (noiseK a A g m n φ) =
    atField (torusK A g m (n+1) a) φ := by
  funext X; rw [atField,torusK]; rfl

variable (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ)
    (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
    (hp : φ ∈ periodicSet a) (hw : Controlled (2*P.κ) w) (hw' : Controlled (2*P.κ) w')
    (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)
    (hx : At x w) (hy : At y w')

include ha h H he hp

theorem density₀_step :
    integrate P.L (scalingDimension ε) (lawAt A a) (density₀ (a*P.L) A g m n) φ =
      vacuum a A g m n * density₀ a A g m (n+1) φ := by
  have hl := lawAt_spec A a
  have hh := Slice.step (by omega) (by exact_mod_cast P.L1) hl
    (actual_local n A g m φ) (torusK_admissible ha h n H he hl hp)
  change (∫ ζ, Z (actual a A g m n φ).fine (noiseK a A g m n φ) ζ ∂lawAt A a) =
    _ * Z _ ((actual a A g m n φ).output _ (noiseK a A g m n φ)) at hh
  rw [actual_coarse ha h n hp,output_eval,vacuum_eq] at hh
  simp_rw [Z_eval,fine_eq] at hh
  unfold integrate density₀ blend
  rw [pow_one]
  exact hh

include hw hj hs hx

theorem density₁_step :
    integrate P.L (scalingDimension ε) (lawAt A a) (density₁ (a*P.L) A g m n j w) φ =
      gain a A j * vacuum a A g m n * density₁ a A g m (n+1)
        (nextSource P.L (scalingDimension ε) j) (torusOne a A g m n j w) φ := by
  have hl := lawAt_spec A a
  have hi := torusK_admissible ha h n H he hl hp
  have h₁ := (marked_product ha h n H he hw hj hs).admissible ha h n H (sourceCost_moments A a hj) hp
  have ht : At x (inNoise (L := P.L) ε φ w) := by
    intro Y hY; funext ζ; rw [inNoise,hx Y hY]; rfl
  have hh := source_step (by omega) (by exact_mod_cast P.L1) hl (actual_local n A g m φ)
    (K := noiseK a A g m n φ) hi ht hj φ h₁
  dsimp only at hh
  rw [actual_coarse ha h n hp,output_eval,vacuum_eq] at hh
  simp_rw [mark_eval,fine_eq] at hh
  unfold integrate density₁ blend
  unfold blend at hh
  rw [pow_one] at hh ⊢
  have hm (x y z w : ℂ) : x * y * z * w = y * z * (x * w) := by ring
  exact hh.trans (hm _ _ _ _)

include hw' hy

theorem density₂_step :
    integrate P.L (scalingDimension ε) (lawAt A a) (density₂ (a*P.L) A g m n j w w') φ =
      gain a A j * vacuum a A g m n *
        (density₂ a A g m (n+1) (nextSource P.L (scalingDimension ε) j)
          (torusOne a A g m n j w) (torusOne a A g m n 0 w') φ +
        density₁ a A g m (n+1) (nextSource P.L (scalingDimension ε) j)
          (torusMerge a A g m n j w w') φ) := by
  let s := actual a A g m n φ
  let K := noiseK a A g m n φ
  let k := weighted A a j φ w
  let l := inNoise (L := P.L) ε φ w'
  have hh := actual_pair_integral ha h n H he hw hw' hj hs hp hx hy
  dsimp only at hh
  rw [output_eval] at hh
  let W := Complex.exp (smearSource (nextSource P.L (scalingDimension ε) j) φ : ℂ)
  have hf (ζ) : density₂ (a*P.L) A g m n j w w' (blend P.L 1 (scalingDimension ε) (φ,ζ)) =
      W * gain a A j * Pair s.fine K k l ζ := by
    rw [show k = (fun Y => normalized (lawAt A a) j * inNoise (L := P.L) ε φ w Y) from rfl,
      pair_mul,Pi.mul_apply, pair_eval]
    unfold density₂ W gain normalized s
    rw [fine_eq,smear_blend P.odd.pos _ hj,Complex.ofReal_add,Complex.exp_add]
    unfold blend
    rw [pow_one]
    have he (x z b w : ℂ) : x * Complex.exp z * w = x * Complex.exp b *
        (Complex.exp (z-b) * w) := by rw [mul_assoc x (Complex.exp b),← mul_assoc (Complex.exp b),
          ← Complex.exp_add,add_sub_cancel]; ring
    exact he _ _ _ _
  rw [integrate]
  simp_rw [hf]
  rw [integral_const_mul,hh,vacuum_eq]
  have hl : atField (torusOne a A g m n 0 w') φ = (actual a A g m n φ).linear
      (lawAt A a) K l := by
    funext Y; rw [atField,torusOne,weighted_zero]; rfl
  unfold density₁ density₂
  rw [hl,← mul_add]
  have he (x y z w : ℂ) : x * y * (z * w) = y * z * (x * w) := by ring
  exact he _ _ _ _

end
end ConformalPhi4.Volume
