import ConformalPhi4.UV.Bulk.Exponent

/-! 在 φ/10 上用一次 B2，四十次方仍有剩余。这个损失只用于
最多两个块的局部因子。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {h a b d : ℝ} {f g : Space X → ℂ} {φ : Space X}
local notation "V" => Space X
local notation "q" => directionNorm 6 (show 2 ≤ 6 by decide) X

def size (φ : V) := 1 + q φ
lemma size_one (φ : V) : 1 ≤ size φ := le_add_of_nonneg_right (apply_nonneg _ _)
lemma size_pos (φ : V) : 0 < size φ := zero_lt_one.trans_le (size_one _)

namespace ExpJet

def convertCost (h : ℝ) := 1 + ∑ j ∈ range 10, (h^j / (j.factorial:ℝ))⁻¹

lemma convert_one (hh : 0 < h) : 1 ≤ convertCost h :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

lemma cap_of_jet (hh : 0 < h) (ha : 0 ≤ a) (hf : fieldJet h f φ ≤ ENNReal.ofReal a) :
    Cap q φ 9 f (convertCost h * a) := by
  intro j hj
  have hj' : j ∈ range 10 := mem_range.mpr (Nat.lt_succ_of_le hj)
  refine (sharp_le_of_fieldJet hh hf hj).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ ha))
  exact le_add_of_nonneg_of_le zero_le_one (single_le_sum
    (f := fun i => (h^i / (i.factorial:ℝ))⁻¹) (fun _ _ => by positivity) hj')

lemma jet_of_cap (hh : 0 < h) (ha : 0 ≤ a) (hf : Cap q φ 9 f a) :
    fieldJet h f φ ≤ ENNReal.ofReal (jetSum h * a) := by
  rw [jetSum,sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  unfold fieldJet activityJet
  refine sum_le_sum fun j hj => ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (hf _ (Nat.le_of_lt_succ (mem_range.mp hj))) zero_le

lemma exp_pair (hh : 0 < h) (ha : 1 ≤ a) (hd : 0 ≤ d)
    (H : JetPair h d a φ f g) {M : ℝ} (hm : 0 ≤ M)
    (hf : ‖Complex.exp (f φ)‖ ≤ M) (hg : ‖Complex.exp (g φ)‖ ≤ M) :
    JetPair h d (jetSum h * price 9 (convertCost h * a) M) φ
      (fun x => Complex.exp (f x)) (fun x => Complex.exp (g x)) := by
  have F : Both q φ 9 d (convertCost h * a) f g := by
    refine ⟨smooth_of_reg H.left,smooth_of_reg H.right,cap_of_jet hh H.pos H.fst,
      cap_of_jet hh H.pos H.snd,?_⟩
    rw [mul_assoc]; exact cap_of_jet hh (mul_nonneg H.pos hd) H.gap
  have hp := one_le_mul_of_one_le_of_one_le (convert_one hh) ha
  have ht := exp_bound F hp hd hm hf hg
  have h₀ : 0 ≤ price 9 (convertCost h*a) M :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (factor_one _)) (pow_nonneg (zero_le_one.trans hp) _)) hm
  refine ⟨mul_nonneg (jetSum_pos hh).le h₀,H.left.exp,H.right.exp,
    jet_of_cap hh h₀ ht.fst,jet_of_cap hh h₀ ht.snd,?_⟩
  rw [mul_assoc]; exact jet_of_cap hh (mul_nonneg h₀ hd) ht.gap

end ExpJet

def massCost (O : Orbit P ε) := 1 + 10*|P.G * O.S.gbar^(-(1:ℝ)/4)|

lemma massCost_one (O : Orbit P ε) : 1 ≤ massCost O :=
  le_add_of_nonneg_right (by positivity)

lemma scale_energy (φ : V) (t : ℝ) : gradientEnergy (t • φ) = t^2 * gradientEnergy φ := by
  unfold gradientEnergy
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  split
  · simp
  · change ‖t • (φ.val.ofLp x).ofLp i‖^2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

def allowance (O : Orbit P ε) (φ : V) :=
  Real.exp (P.κ * gradientEnergy φ / 2 - O.S.gbar * quarticOn (blockRegion X) φ / 8)

lemma allowance_pos (O : Orbit P ε) (φ : V) : 0 < allowance O φ := Real.exp_pos _

lemma absorb_le {m : ℕ} (hm : m ≤ 50) (O : Orbit P ε) (hx : IsPoly P.L n X) (hn : X.card ≤ 8) (φ : V) :
    size φ ^ m * allowance O φ ≤ (massCost O)^m * largeReg P.κ φ := by
  have hvol : (1/2:ℝ≥0∞) ≤ volume (blockRegion X \ ∅) := by
    simpa [scaledRegion] using scaled_volume_ge (L := 4) (by decide) hx.1.1 (W := ∅) (by simp)
  have hp := (estimate O (O.J 0)).pointwiseField X n hx hn ∅ MeasurableSet.empty
    (Set.empty_subset _) hvol ((1/10:ℝ) • φ) 1 (by decide)
  rw [pow_one,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/10),
    Set.sdiff_empty,quarticOn_smul,largeReg,scale_energy] at hp
  let T := O.S.gbar * quarticOn (blockRegion X) φ
  let R := P.κ * gradientEnergy φ
  let u := (1/8)*((1/10:ℝ)^4)*T + (1/10:ℝ)^2*R
  have ht : 0 ≤ T := mul_nonneg O.S.pos.le (sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity)
  have hr : 0 ≤ R := mul_nonneg P.κp.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp)
  have hu : 0 ≤ u := by unfold u; positivity
  have he : (1/10:ℝ)*q φ ≤ |P.G * O.S.gbar^(-(1:ℝ)/4)| * Real.exp u := by
    push_cast at hp
    refine hp.trans ?_
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul (le_abs_self _) ?_ (Real.exp_pos _).le (abs_nonneg _)
    exact le_of_eq (congrArg Real.exp (by unfold u T R; ring))
  have hb : size φ ≤ massCost O * Real.exp u := by
    unfold size massCost
    rw [add_mul,one_mul,mul_assoc]
    linarith only [he,Real.one_le_exp hu]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_pos _).le hb m)
    (allowance_pos ..).le).trans ?_
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,allowance,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans (massCost_one O)) _)
  apply Real.exp_le_exp.mpr
  change (↑(m:ℕ):ℝ) * u + (R / 2 - T / 8) ≤ R
  have hl : (m:ℝ) ≤ 50 := by exact_mod_cast hm
  have hv := mul_le_mul_of_nonneg_right hl hu
  unfold u at *; linarith only [ht,hr,hv]

lemma absorb (O : Orbit P ε) (hx : IsPoly P.L n X) (hn : X.card ≤ 8) (φ : V) :
    size φ ^ 40 * allowance O φ ≤ (massCost O)^40 * largeReg P.κ φ := by
  exact absorb_le (by decide) O hx hn φ

def expCost (O : Orbit P ε) (a b : ℝ) :=
  jetSum O.S.rg.h * ExpJet.factor 9 * (ExpJet.convertCost O.S.rg.h * a)^10 *
    b * (massCost O)^40

lemma expCost_nn (O : Orbit P ε) (a : ℝ) (hb : 0 ≤ b) : 0 ≤ expCost O a b := by
  have hh := jetSum_pos O.hpos
  have hp := zero_le_one.trans (ExpJet.factor_one 9)
  unfold expCost; positivity

theorem stabilized (O : Orbit P ε) (hx : IsPoly P.L n X) (hn : X.card ≤ 8)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (H : JetPair O.S.rg.h d (a * size φ ^ 4) φ f g)
    (hf : ‖Complex.exp (f φ)‖ ≤ b * allowance O φ)
    (hg : ‖Complex.exp (g φ)‖ ≤ b * allowance O φ) :
    JetPair O.S.rg.h d (expCost O a b * largeReg P.κ φ) φ
      (fun x => Complex.exp (f x)) (fun x => Complex.exp (g x)) := by
  have hc := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (size_one φ) (n := 4))
  refine (ExpJet.exp_pair O.hpos hc hd H (mul_nonneg hb (allowance_pos ..).le) hf hg).mono hd ?_
  have hh := jetSum_pos O.hpos
  have hp := zero_le_one.trans (ExpJet.factor_one 9)
  have h₁ : 0 ≤ jetSum O.S.rg.h * ExpJet.factor 9 * (ExpJet.convertCost O.S.rg.h * a)^10 * b :=
    by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (absorb O hx hn φ) h₁).trans_eq (mul_assoc ..).symm)
  unfold ExpJet.price
  rw [← mul_assoc (ExpJet.convertCost _) a,mul_pow,← pow_mul]
  exact le_of_eq (by ring)

end
end ConformalPhi4.Flow.FC.UV.Bulk
