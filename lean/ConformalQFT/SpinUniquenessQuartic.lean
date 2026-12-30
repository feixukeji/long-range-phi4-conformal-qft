import ConformalQFT.SpinUniquenessColors

/-! In half-sum/half-difference coordinates the nonradial part of the
single-site log weight is a *positive* multiple of `u^4 + v^4`.
Each factor of this polynomial adds four ports of the same color. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {R ι : Type} [Ring R] [Fintype R] [Fintype ι] [DecidableEq ι]

def quartic (v : Plane) := ∑ a, v a ^ 4

lemma quartic_nonneg (v : Plane) : 0 ≤ quartic v :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma quartic_eq (v : Plane) : quartic v = v 0 ^ 4 + v 1 ^ 4 := by
  have he : (Finset.univ : Finset Bit) = {0,1} := by decide
  simp [quartic,he]

lemma potential_identity (a g : ℝ) (v : Plane) :
    -a * (v 0 + v 1)^2 - g * (v 0 + v 1)^4 - a * (v 0 - v 1)^2 - g * (v 0 - v 1)^4 =
      -2*a * radiusSq v - 6*g * radiusSq v ^ 2 + 4*g * quartic v := by
  rw [quartic_eq,radiusSq]
  ring

def ports (c : ι → R →+* Bit) (f : R → ℝ) (v : Plane) :=
  ∑ r, f r * ∏ i, v (c i r)

omit [DecidableEq ι] in
lemma ports_cont (c : ι → R →+* Bit) (f : R → ℝ) : Continuous (ports c f) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_finsetProd _ fun _ _ => continuous_apply _)

lemma turn_continuous (v : Plane) : Continuous fun t => turn t v := continuous_pi (turn_cont v)

lemma angular_ports (c : ι → R →+* Bit) (f : R → ℝ) (h : Tests ⊤ Finset.univ c f)
    (v : Plane) : 0 ≤ ∫ t in (0:ℝ)..(2 * Real.pi), ports c f (turn t v) := by
  have ha := angular_nonneg v ⊤ Finset.univ c f h
  rw [colors_top] at ha
  unfold ports
  rw [intervalIntegral.integral_finsetSum (fun r _ =>
    (show Continuous (fun t => f r * ∏ i, turn t v (c i r)) from
      continuous_const.mul (continuous_finsetProd _ fun _ _ => turn_cont _ _)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  exact ha

def extra (c : ι → R →+* Bit) (n : ℕ) :
    ι ⊕ (Fin n × Fin 4) → (R × (Fin n → Bit)) →+* Bit :=
  Sum.elim (fun i => (c i).comp (RingHom.fst _ _))
    (fun p => (Pi.evalRingHom (fun _ => Bit) p.1).comp (RingHom.snd _ _))

omit [DecidableEq ι] in
lemma extra_test (c : ι → R →+* Bit) (f : R → ℝ) (h : Tests ⊤ Finset.univ c f) (n : ℕ) :
    Tests ⊤ Finset.univ (extra c n) (fun r => f r.1) := by
  intro H _ he
  refine map_nonneg H (RingHom.fst _ _) (f := f) (h _ le_top ?_)
  rintro _ ⟨⟨r,u⟩,hr,rfl⟩
  have ht := he _ hr
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at ht
  change (∑ i, c i r) + (∑ j : Fin n, ∑ _ : Fin 4, u j) = 0 at ht
  have h4 (a : Bit) : (∑ _ : Fin 4, a) = 0 := by revert a; decide
  simp only [h4,Finset.sum_const_zero,add_zero] at ht
  exact ht

omit [DecidableEq ι] in
lemma extra_ports (c : ι → R →+* Bit) (f : R → ℝ) (n : ℕ) (v : Plane) :
    ports (extra c n) (fun r => f r.1) v = ports c f v * quartic v ^ n := by
  unfold ports
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have he : quartic v ^ n = ∑ u : Fin n → Bit, ∏ i, (v (u i))^4 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) a => v a ^ 4)]
    simp [quartic]
  rw [he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  change f r * ((∏ i, v (c i r)) * ∏ j : Fin n, ∏ _ : Fin 4, v (u j)) = _
  simp [mul_assoc]

lemma quartic_cont : Continuous quartic :=
  continuous_finsetSum _ fun a _ => (continuous_apply a).pow _

lemma angular_exp_ge (c : ι → R →+* Bit) (f : R → ℝ) (h : Tests ⊤ Finset.univ c f)
    (v : Plane) {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    (b^m / m.factorial) * (∫ t in (0:ℝ)..(2 * Real.pi),
      ports (extra c m) (fun r => f r.1) (turn t v)) ≤
      ∫ t in (0:ℝ)..(2 * Real.pi), ports c f (turn t v) * Real.exp (b * quartic (turn t v)) := by
  let F (t : ℝ) := ports c f (turn t v)
  let G (t : ℝ) := b * quartic (turn t v)
  let term (n : ℕ) (t : ℝ) := F t * (G t ^ n / n.factorial)
  have hF : Continuous F := (ports_cont c f).comp (turn_continuous v)
  have hG : Continuous G := continuous_const.mul (quartic_cont.comp (turn_continuous v))
  have hT (n : ℕ) : Continuous (term n) := hF.mul ((hG.pow n).div_const _)
  have he (n : ℕ) (t : ℝ) : term n t =
        (b^n / n.factorial) * ports (extra c n) (fun r => f r.1) (turn t v) := by
      unfold term F G
      rw [extra_ports,mul_pow]
      ring
  have hpos (n : ℕ) : 0 ≤ ∫ t in (0:ℝ)..(2 * Real.pi), term n t := by
    simp_rw [he,intervalIntegral.integral_const_mul]
    exact mul_nonneg (by positivity) (angular_ports _ _ (extra_test c f h n) v)
  let μ := volume.restrict (Ioc (0:ℝ) (2 * Real.pi))
  have hpi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hs (t : ℝ) : HasSum (fun n : ℕ => G t ^ n / n.factorial) (Real.exp (G t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ht : Tendsto (fun k => ∫ t, ∑ n ∈ Finset.range k, term n t ∂μ) atTop
      (𝓝 (∫ t, F t * Real.exp (G t) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖F t‖ * Real.exp (G t))
      (fun k => (continuous_finsetSum _ fun n _ => hT n).aestronglyMeasurable)
      ((hF.norm.mul hG.rexp).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
      (ae_of_all _ fun t => ((hs t).mul_left (F t)).tendsto_sum_nat)
    intro k
    refine ae_of_all _ fun t => ?_
    have hg : 0 ≤ G t := mul_nonneg hb (quartic_nonneg _)
    have hn (n : ℕ) : 0 ≤ G t ^ n / n.factorial := by positivity
    unfold term
    rw [← Finset.mul_sum,norm_mul,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => hn _)]
    exact mul_le_mul_of_nonneg_left (((hs t).summable.sum_le_tsum _ (fun n _ => hn n)).trans_eq
      (hs t).tsum_eq) (norm_nonneg _)
  rw [← intervalIntegral.integral_const_mul,← funext (he m),
    intervalIntegral.integral_of_le hpi,intervalIntegral.integral_of_le hpi]
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop m] with k hk
  rw [integral_finsetSum _ fun n _ => (hT n).integrableOn_Icc.mono_set Ioc_subset_Icc_self]
  exact Finset.single_le_sum (f := fun n => ∫ t, term n t ∂μ) (fun n _ => by
    simpa only [intervalIntegral.integral_of_le hpi,μ] using hpos n) (Finset.mem_range.mpr hk)

lemma angular_exp (c : ι → R →+* Bit) (f : R → ℝ) (h : Tests ⊤ Finset.univ c f)
    (v : Plane) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ ∫ t in (0:ℝ)..(2 * Real.pi), ports c f (turn t v) * Real.exp (b * quartic (turn t v)) :=
  (mul_nonneg (by positivity) (angular_ports _ _ (extra_test c f h 0) v)).trans
    (angular_exp_ge c f h v hb 0)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
