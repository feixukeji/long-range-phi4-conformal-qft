import ConformalPhi4.UV.Marked.Interior

/-! 两个截止的频带在裸坐标中的差有与深度无关的 L¹ 上界。
第 k 层代价是 L^((3−2Δ)k) L^(−2k)，利用 2Δ > 1。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {J : O.S.rg.Shell}

def refBand (D : DCutoff) (L : ℕ) (d : ℝ) (i : ℕ) (x : E3) :=
  D.P d ((L:ℝ)^i)⁻¹ 1 (euclid x)

def diffBand (O : Orbit P e) (D : DCutoff) (i : ℕ) (x : E3) :=
  Aux.bands O.S.D P.L i x - refBand D P.L (scalingDimension e) i x

def diffLayer (O : Orbit P e) (J : O.S.rg.Shell) (k : ℕ) (x : E3) :=
  ((O.J k).D.Γ : E3 → ℝ) x - (J.D.Γ : E3 → ℝ) x

lemma ref_succ (hj : ReferenceShell O D J) (k : ℕ) (x : E3) :
    refBand D P.L (scalingDimension e) (k+1) x =
    refBand D P.L (scalingDimension e) k x +
      (((P.L:ℝ)^k)^(-O.S.D.Δ))^2 * (J.D.Γ : E3 → ℝ) (((P.L:ℝ)^k)⁻¹ • x) := by
  have hl := zero_lt_one.trans P.L1
  have hd : 1 ≤ 2 * scalingDimension e := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.1]
  rw [hj.gamma,Aux.scale_sq (pow_pos hl k),O.S.M.delta]
  simp only [refBand,DCutoff.P,map_smul]
  rw [Cov141.PU_scale (pow_pos hl k) (inv_nonneg.mpr hl.le) (inv_le_one_of_one_le₀ P.L1.le),
    one_div,pow_succ,mul_inv,div_eq_mul_inv,mul_comm (P.L:ℝ)⁻¹,add_comm,
    Cov141.PU_add hd D.u_cont]

lemma diff_succ (hj : ReferenceShell O D J) (k : ℕ) (x : E3) :
    diffBand O D (k+1) x = diffBand O D k x + ((P.L:ℝ)^k)^(-(2*O.S.D.Δ)) *
      diffLayer O J k (((P.L:ℝ)^k)⁻¹ • x) := by
  unfold diffBand diffLayer
  rw [ref_succ hj,Aux.bands,sum_range_succ,Aux.bands,show ((O.J k).D.Γ : E3 → ℝ) = noiseGamma O.S.D P.L k from O.norm.gamma k,
    Aux.scale_sq (pow_pos (zero_lt_one.trans P.L1) k)]
  ring

lemma diff_bound (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    ∃ A ≥ (0:ℝ), ∀ k x, |diffLayer O J k x| ≤ A * (((P.L:ℝ)^k)^2)⁻¹ := by
  let b := N.U * (1+N.W)
  let t := (P.L:ℝ)^(-(3-e)/2)
  let A := max (2*N.K₁) (b+t*b)
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨A,(mul_nonneg zero_le_two N.kp.le).trans (le_max_left ..),fun k x => ?_⟩
  by_cases hk : k = 0
  · rw [hk,pow_zero,one_pow,inv_one,mul_one]
    have hu (I : O.S.rg.Shell) : |(I.D.Γ : E3 → ℝ) x| ≤ N.K₁ := by
      simpa only [sub_zero,show O.S.rg.K₁ = N.K₁ from rfl] using (I.M.kernel_bound x 0).trans I.D.gammaOrigin
    exact (abs_sub ..).trans ((add_le_add (hu (O.J 0)) (hu J)).trans
      (by rw [← two_mul]; exact le_max_left ..))
  have hh := hj.covariance hg hk
  have hd : O.S.rg.decay k = (((P.L:ℝ)^k)^2)⁻¹ := by
    rw [← pow_mul,Nat.mul_comm k]; rfl
  have hs (I : O.S.rg.Shell) : (I.D.Γ : E3 → ℝ) x =
      (I.D.C : E3 → ℝ) x - t * (I.D.Cp : E3 → ℝ) ((P.L:ℝ)⁻¹ • x) :=
    eq_sub_of_add_eq (I.D.covariance_split x).symm
  rw [diffLayer,hs,hs,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg ht,← hd]
  refine (add_le_add (hh.nC x) (mul_le_mul_of_nonneg_left (hh.nCp ((P.L:ℝ)⁻¹ • x)) ht)).trans ?_
  change b*_ + t*(b*_) ≤ A * _
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (O.S.rg.decay_unit k).1

def ball (L : ℕ) := Metric.closedBall (0:E3) (L:ℝ)

lemma diff_off (O : Orbit P e) (J : O.S.rg.Shell) (k : ℕ) (x : E3)
    (hx : x ∉ ball P.L) : diffLayer O J k x = 0 := by
  have hh : (P.L:ℝ) ≤ euclideanLength x :=
    (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)).le.trans (toLp_ge x)
  rw [diffLayer,(O.J k).D.support x hh,J.D.support x hh,sub_zero]

lemma diff_int (O : Orbit P e) (J : O.S.rg.Shell) (k : ℕ) :
    Integrable (diffLayer O J k) :=
  ((sm_cont _).sub (sm_cont _)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall _ _) (diff_off O J k))

lemma layer_integral (O : Orbit P e) (J : O.S.rg.Shell) (k : ℕ) {A : ℝ}
    (ha : ∀ x, |diffLayer O J k x| ≤ A * (((P.L:ℝ)^k)^2)⁻¹) :
    (∫ x, |diffLayer O J k x|) ≤ volume.real (ball P.L) * (A * (((P.L:ℝ)^k)^2)⁻¹) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball P.L)
    (fun x hx => abs_eq_zero.mpr (diff_off O J k x hx))]
  have hb : IsCompact (ball P.L) := isCompact_closedBall _ _
  exact (integral_mono (diff_int O J k).abs.integrableOn
    (integrableOn_const hb.measure_lt_top.ne) ha).trans_eq (by rw [setIntegral_const,smul_eq_mul])

lemma scaled_integral (O : Orbit P e) (J : O.S.rg.Shell) (k : ℕ) {A : ℝ}
    (ha : ∀ x, |diffLayer O J k x| ≤ A * (((P.L:ℝ)^k)^2)⁻¹) :
    let u := fun x : E3 => ((P.L:ℝ)^k)^(-(2*O.S.D.Δ)) *
      diffLayer O J k (((P.L:ℝ)^k)⁻¹ • x)
    Integrable u ∧ (∫ x, |u x|) ≤
      volume.real (ball P.L) * A * ((P.L:ℝ)^(1-2*O.S.D.Δ))^k := by
  intro u
  have hl := zero_lt_one.trans P.L1
  have hr := pow_pos hl k
  constructor
  · exact ((diff_int O J k).comp_smul (inv_ne_zero hr.ne')).const_mul _
  unfold u
  simp_rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr (-(2*O.S.D.Δ)))]
  rw [integral_const_mul,Measure.integral_comp_smul volume
    (fun x => |diffLayer O J k x|) ((P.L:ℝ)^k)⁻¹,show Module.finrank ℝ E3 = 3 by simp,
    inv_pow,inv_inv,abs_of_pos (by positivity),smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (layer_integral O J k ha)
    (by positivity)) (by positivity)).trans_eq ?_
  have he : ((P.L:ℝ)^k)^(-(2*O.S.D.Δ)) * ((P.L:ℝ)^k)^3 * (((P.L:ℝ)^k)^2)⁻¹ =
      ((P.L:ℝ)^(1-2*O.S.D.Δ))^k := by
    rw [← Real.rpow_natCast (x := (P.L:ℝ)^k) (n := 3),
      ← Real.rpow_natCast (x := (P.L:ℝ)^k) (n := 2),← Real.rpow_neg hr.le,
      ← Real.rpow_add hr,← Real.rpow_add hr,← Real.rpow_natCast_mul hl.le,
      mul_comm (k:ℝ), Real.rpow_mul_natCast hl.le]
    push_cast
    ring_nf
  rw [← he]; ring

theorem bands_integral (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    ∃ C ≥ (0:ℝ), ∀ i, Integrable (diffBand O D i) ∧ (∫ x, |diffBand O D i x|) ≤ C := by
  obtain ⟨A,hA,ha⟩ := diff_bound hj hg
  let q := (P.L:ℝ)^(1-2*O.S.D.Δ)
  let B := volume.real (ball P.L) * A
  have hp : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg P.L1 (by linarith [O.S.delta_bounds.1])
  have hb : 0 ≤ B := mul_nonneg measureReal_nonneg hA
  have hs := (hasSum_geometric_of_lt_one hp hq).mul_left B
  refine ⟨B * (1-q)⁻¹,by have := sub_pos.mpr hq; positivity,fun i => ?_⟩
  have hu : ∀ k, Integrable (diffBand O D k) ∧
      (∫ x, |diffBand O D k x|) ≤ ∑ l ∈ range k, B * q^l := by
    intro k
    induction k with
    | zero =>
      have hz : diffBand O D 0 = 0 := by
        funext x; simp [diffBand,Aux.bands,refBand,DCutoff.P,Cov141.PU]
      rw [hz]; simp
    | succ k ih =>
      obtain ⟨hi,ht⟩ := scaled_integral O J k (ha k)
      rw [funext (diff_succ hj k),sum_range_succ]
      refine ⟨ih.1.add hi,?_⟩
      refine (integral_mono (ih.1.add hi).abs (ih.1.abs.add hi.abs)
        (fun x => abs_add_le ..)).trans ?_
      erw [integral_add ih.1.abs hi.abs]
      exact add_le_add ih.2 ht
  exact ⟨(hu i).1,(hu i).2.trans (hs.summable.sum_le_tsum _ (fun _ _ => mul_nonneg hb (pow_nonneg hp _)) |>.trans_eq hs.tsum_eq)⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
