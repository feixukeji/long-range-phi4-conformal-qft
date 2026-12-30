import ConformalPhi4.UV.Trajectory
import ConformalPhi4.Cov142
import ConformalPhi4.BMSUniformEnergy

/-! 把壳估计用到两组实际 Wick 数据。核漂移以存储在 L∞
中的三个加权代表计算，根本不需要为它们选择逐点相等的版本。 -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {O : Orbit P ε} {J : O.S.rg.Shell} {D : DCutoff}

def paired (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) : Bool → Cov
  | true => (O.J k).D.cov
  | false => J.D.cov

theorem ReferenceShell.covariance (h : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    {k : ℕ} (hk : k ≠ 0) :
    CovHyp (paired O J k) P.L (2 * scalingDimension ε)
      (N.U * (1+N.W)) (O.S.rg.decay k) := by
  let L := (P.L:ℝ)
  let s := (L^k)⁻¹
  let u := Cov141.cv volume (O.S.D.g : E3 → ℝ)
  let w := Cov141.cv volume (O.S.D.ρ : E3 → ℝ)
  have hl := P.L1.le
  have hp : 1 ≤ 2*O.S.D.Δ := by linarith [O.S.delta_bounds.1]
  have hL := zero_lt_one.trans P.L1
  have hc := covHyp O.S.M.uok O.S.M.wok hp P.odd.pos
    (s := s) (by unfold s L; positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hl))
  have he (i) (hi : i ≠ 0) := noiseCovariance_pos_eq_Ck O.S.D O.S.par
    P.odd P.L180 O.S.delta_bounds.1 O.S.delta_bounds.2 O.S.M.uok O.S.M.wok hi
  have h₀ : (J.D.C : E3 → ℝ) = Cov141.PU (2*O.S.D.Δ) u 0 1 := by
    funext x
    rw [h.wick,DCutoff.P,O.S.M.delta]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hu (y) : D.u (euclid y) = u y := by
      unfold u; rw [hg,← D.shell_eq,DCutoff.shell,cvl_apply D.bump_compact]; rfl
    rw [← map_smul euclid,hu]
  have eq : paired O J k = covs (2*O.S.D.Δ) u w L s := by
    funext b
    cases b
    · change Cov.mk J.D.C J.D.Cp = Cov.mk _ _
      rw [h.same,h₀]
    · change Cov.mk (O.J k).D.C (O.J k).D.Cp = Cov.mk _ _
      have hpow : ((P.L:ℝ)^(k+1))⁻¹ = s / L := by
        unfold s L; rw [pow_succ,mul_inv,div_eq_mul_inv]
      rw [O.norm.wick,O.norm.next,show O.S.rg.L = P.L from rfl,funext (he _ hk),funext (he _ (Nat.succ_ne_zero k)),hpow]
  have hpow : s^2 = O.S.rg.decay k := by
    unfold s; rw [inv_pow,← pow_mul,Nat.mul_comm]; rfl
  rw [eq,← O.S.M.delta,← hpow]
  exact hc

def powerCost (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => a * powerCost a i + a^i

lemma powerCost_nn {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : 0 ≤ powerCost a i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact add_nonneg (mul_nonneg ha ih) (pow_nonneg ha i)

lemma powerCost_bound {x y a d : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a)
    (hd : |x-y| ≤ d) (i : ℕ) : |x^i-y^i| ≤ powerCost a i * d := by
  have ha := (abs_nonneg _).trans hx
  have hp := (abs_nonneg _).trans hd
  induction i with
  | zero => simp [powerCost]
  | succ i ih =>
    rw [show x^(i+1)-y^(i+1) = x*(x^i-y^i)+y^i*(x-y) by ring,powerCost,add_mul,mul_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    exact add_le_add (mul_le_mul hx ih (abs_nonneg _) ha)
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy i) hd (abs_nonneg _) (pow_nonneg ha _))

section
variable {W : Bool → Cov} {L : ℕ} {b d Δ : ℝ}

def vpCost (L : ℕ) (Δ b : ℝ) (i : ℕ) :=
  let A := (L:ℝ)^(2*Δ) * b
  powerCost A i * A + powerCost b i * b

lemma power_bound (h : CovHyp W L (2*Δ) b d) (i : ℕ) (x : E3) :
    |covariancePower L Δ (W true) i x - covariancePower L Δ (W false) i x| ≤
      vpCost L Δ b i * d := by
  let t := (L:ℝ)^(2*Δ)
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he (j) : |t * (W j).C ((L:ℝ) • x)| ≤ t*b := by
    rw [abs_mul,abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left (h.C_le j _) ht
  have hd : |t * (W true).C ((L:ℝ) • x) - t * (W false).C ((L:ℝ) • x)| ≤ t*b*d := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.nC _) ht
  rw [covariancePower,covariancePower,sub_sub_sub_comm,vpCost]
  simp only [add_mul,mul_assoc]
  exact (abs_sub _ _).trans (add_le_add (powerCost_bound (he true) (he false)
    (hd.trans_eq (mul_assoc ..)) i) (powerCost_bound (h.Cp_le true x) (h.Cp_le false x)
      (h.nCp x) i))

lemma kernel_cost (h : CovHyp W L (2*Δ) b d) {v w : WeightedKernels}
    (hv : CovarianceKernels L (3-4*Δ) (W true) v)
    (hw : CovarianceKernels L (3-4*Δ) (W false) w) (i : Fin 3) :
    ‖v.data i - w.data i‖ ≤ vpCost L Δ b (i.val+1) * d := by
  have hg := power_bound h (i.val+1)
  have hn := (abs_nonneg _).trans (hg 0)
  rw [Lp.norm_def,eLpNorm_exponent_top]
  apply ENNReal.toReal_le_of_le_ofReal hn
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [Lp.coeFn_sub (v.data i) (w.data i),v.weight_rep i,w.weight_rep i,hv i,hw i,
    v.supported i,w.supported i] with x hx h₁ h₂ h₃ h₄ hz hz'
  rw [hx,Pi.sub_apply]
  rcases le_total 1 ‖x‖ with hL|hL
  · rw [hz hL,hz' hL,sub_self,norm_zero]; exact hn
  have ha : 0 ≤ kernelExponent i := by unfold kernelExponent; positivity
  have hle := Real.rpow_le_one (norm_nonneg x) hL ha
  rw [← h₁,← h₂,h₃,h₄,← smul_sub,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show scalingDimension (3-4*Δ) = Δ by unfold scalingDimension; ring]
  exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (hg _)

end

theorem ReferenceShell.kernel (h : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    ∃ C ≥ (0:ℝ), ∀ k : ℕ, k ≠ 0 →
      ‖(O.J k).v0 - J.v0‖ ≤ C * O.S.rg.decay k := by
  let c (i : Fin 3) := vpCost P.L (scalingDimension ε) (N.U * (1+N.W)) (i.val+1)
  let C := ∑ i, |c i|
  have hp : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨C,hp,fun k hk => ?_⟩
  have hc := h.covariance hg hk
  have he : 3-4*scalingDimension ε = ε := by unfold scalingDimension; ring
  have hv (i : Fin 3) := kernel_cost hc (v := (O.J k).v) (w := J.v)
    (by rw [he]; exact (O.J k).hv) (by rw [he]; exact J.hv) i
  change ‖(O.J k).v.data - J.v.data‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hp (O.S.rg.decay_unit k).1)).mpr fun i => ?_
  exact (hv i).trans (mul_le_mul_of_nonneg_right ((le_abs_self (c i)).trans
    (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
    (O.S.rg.decay_unit k).1)

end
end ConformalPhi4.Flow.FC.UV
