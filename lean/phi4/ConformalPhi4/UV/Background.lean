import ConformalPhi4.UV.Aligned
import ConformalPhi4.Volume.PeriodPath

/-! 同一裸模型的局部背景增量。取总深度 n，不保留末端的高斯场。
相同的裸长度直接给出同一个积分，避免不同末端范围的估计。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000

def powerInt (D : DCutoff) (i : ℕ) := ∫ x : R3, D.g x ^ i

theorem powerInt_pos {D : DCutoff} (hd : ∃ x, D.g x ≠ 0) {i : ℕ} (hi : i ≠ 0) :
    0 < powerInt D i := by
  obtain ⟨x,hx⟩ := hd
  have h := D.smooth.continuous.pow i
  have hc : HasCompactSupport (fun y => D.g y ^ i) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (1/2)) fun y hy => by
      rw [D.support y (by simpa [Metric.mem_closedBall] using hy),zero_pow hi]
  exact integral_pos_of_integrable_nonneg_nonzero h (h.integrable_of_hasCompactSupport hc)
    (fun y => pow_nonneg (D.nonneg y) i) (pow_ne_zero i hx)

lemma supported_probe (D : DCutoff) (t : ℝ) : Volume.CompactPath (t • D.bump) :=
  HasCompactSupport.mul_left D.bump_compact

def probeAt (D : DCutoff) (t : ℝ) (a : ℕ) [NeZero a] : Sm :=
  Volume.wrap a (supported_probe D t)

def background (D : DCutoff) (Δ Λ t : ℝ) (q : ℕ) : Sm :=
  scl (Λ^(-Δ)) Λ⁻¹ (probeAt D t (q+3))

def partition (D : DCutoff) (Δ g m a : ℝ) (γ : Measure Sm) (v : Sm) :=
  ∫ φ, Real.exp (-D.V Δ g m a (φ + v)) ∂γ

theorem partition_pos {D : DCutoff} {g : ℝ} (hg : 0 < g) (Δ m a : ℝ)
    (γ : Measure Sm) [IsProbabilityMeasure γ] (v : Sm) : 0 < partition D Δ g m a γ v := by
  have hf : Measurable (fun φ : Sm => φ + v) := measurable_id.add_const _
  have := Measure.isProbabilityMeasure_map (μ := γ) hf.aemeasurable
  have he := integral_exp_pos (D.integrable_density (γ := γ.map (fun φ => φ + v)) hg Δ m a)
  rw [integral_map (f := fun φ => Real.exp (-D.V Δ g m a φ)) hf.aemeasurable (D.measurable_V Δ g m a).neg.exp.aestronglyMeasurable] at he
  exact he

def response (D : DCutoff) (Δ g m : ℝ) (L n q : ℕ) (γ : Measure Sm) (t : ℝ) :=
  let Z := partition D Δ g m (side L n q) γ
  Real.log (Z (background D Δ ((L:ℝ)^n) t q)) - Real.log (Z 0)

lemma response_pow (D : DCutoff) (Δ g m : ℝ) (L n k q : ℕ) (γ : Measure Sm) :
    response D Δ g m (L^k) n q γ = response D Δ g m L (k*n) q γ := by
  funext t
  simp only [response,side_pow,Nat.cast_pow,pow_mul]

variable {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {M : NoiseBasis σ}
  {P : Plan N} {Q : Plan M} {D : DCutoff}
  {ε g m C : ℝ} {A : D.Dynamics P ε} {B : D.Dynamics Q ε}

/-- 这里没有第二组块长，也没有极限测度。余项常数在 ε、n 之前选择。
允许体积门限依赖于 ε、n 和初值。 -/
def FiniteExpansion (D : DCutoff) (P : Plan N) :=
  ∃ C ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε,
    ∀ g m : ℝ, 0 < g → ∀ n : ℕ, Through A g m n →
    ∀ᶠ q : ℕ in atTop, ∀ γ, D.Gaussian (scalingDimension ε) P.L n q γ →
      ∀ t : ℝ, t = 1 ∨ t = 2 →
      |response D (scalingDimension ε) g m P.L n q γ t -
        firstOrder (A.S.rg.gbar + (A.path g m n).1) (A.path g m n).2.1
          (D.P (scalingDimension ε) 0 1 0) (powerInt D 2) (powerInt D 4) t| ≤ C * ε^2

lemma wick_bound (A : D.Dynamics P ε) : |D.P (scalingDimension ε) 0 1 0| ≤ N.K₁ := by
  have h : |(A.J.D.Cp : E3 → ℝ) 0| ≤ N.K₁ := A.J.cp_bound
  simp only [A.next,A.wick,map_zero] at h
  exact h

theorem FiniteExpansion.aligned (hd : ∃ x, D.g x ≠ 0) (h : FiniteExpansion D P)
    (h' : FiniteExpansion D Q) {k : ℕ} (he : Q.L = P.L^k) : AlignedBound D P Q k := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨E,hE,h'⟩ := h'
  let c := min (powerInt D 2) (powerInt D 4)
  have hc : 0 < c := lt_min (powerInt_pos hd (by decide)) (powerInt_pos hd (by decide))
  let K := max N.K₁ (max C E)
  have hK : 0 ≤ K := N.kp.le.trans (le_max_left _ _)
  let U := (6*K+3)*(K/c)
  refine ⟨U + |Q.C|,by unfold U; positivity,?_⟩
  filter_upwards [h,h'] with ε hp hq
  intro A B m hm j hj
  let g := D.center P.L ε
  have hg : 0 < g := A.S.pos
  obtain ⟨q,hu,hv⟩ := ((hp A g m hg (k*j) hj).and
    (hq B g m hg j (fun i _ => hm.1 i))).exists
  obtain ⟨γ,hγ⟩ := D.exists_gaussian (scalingDimension ε) P.odd.pos (k*j) q
  have hγ' : D.Gaussian (scalingDimension ε) Q.L j q γ := by
    rw [he,gaussian_pow]; exact hγ
  have hx : TwoTests ε K c (A.S.rg.gbar + (A.path g m (k*j)).1) (A.path g m (k*j)).2.1
      (B.S.rg.gbar + (B.path g m j).1) (B.path g m j).2.1 := by
    refine ⟨_,_,_,response D (scalingDimension ε) g m P.L (k*j) q γ,
      (wick_bound A).trans (le_max_left _ _),min_le_left _ _,min_le_right _ _,fun t ht => ?_⟩
    have ht' := hv γ hγ' t ht
    have eq : response D (scalingDimension ε) g m Q.L j q γ =
        response D (scalingDimension ε) g m P.L (k*j) q γ := by rw [he,response_pow]
    rw [eq] at ht'
    exact ⟨(hu γ hγ t ht).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C E).trans (le_max_right _ _)) (sq_nonneg _)),
      ht'.trans (mul_le_mul_of_nonneg_right
        ((le_max_right C E).trans (le_max_right _ _)) (sq_nonneg _))⟩
  have hv := hm.2.2.1 j
  rw [Real.rpow_two] at hv
  have hz := (hx.separate hc hK).2
  rw [add_mul]
  have ha := abs_sub_le (A.path g m (k*j)).2.1 (B.path g m j).2.1 0
  rw [sub_zero,sub_zero] at ha
  exact ha.trans (add_le_add hz (hv.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))))

theorem FiniteExpansion.compare (hd : ∃ x, D.g x ≠ 0) (h : FiniteExpansion D P)
    (h' : FiniteExpansion D Q) {k : ℕ} (hk : 0 < k) (he : Q.L = P.L^k) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (B : D.Dynamics Q ε),
      ∀ μ ν, OnCritical A μ → OnCritical B ν → μ = ν := by
  filter_upwards [(h.aligned hd h' he).common hk hd] with ε hε
  intro A B μ ν hμ hν
  obtain ⟨hg,m,ha,hb⟩ := hε A B
  exact (hμ _ m ha hg).of_common_power (hν _ m hb hg) hk one_pos (by rw [pow_one,he])

end
end ConformalPhi4.Flow.FC.UV
