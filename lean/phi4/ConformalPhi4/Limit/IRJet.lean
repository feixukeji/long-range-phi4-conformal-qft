import ConformalPhi4.Limit.IRMark

/-! 两个方向落在源指数、分落在源与奇余项、都落在偶余项这三笔费用。
jetDiff 是末层中心图中半径 q 的根积分，先减真空再扩大图。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
open Abstract (Budget Source)

lemma jet_price {U V W a b e t q x y Z w : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (ha : 0 < a) (hz : a ≤ Z) (hb : 0 ≤ b) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hp : 0 ≤ w) (hp' : w ≤ 1) (hq : |q| ≤ U*t*w) (hx : |x| ≤ V*b*w) (hy : |y| ≤ W*e*w) :
    |q^2 + (2*q*x+y)/Z| ≤ (U^2+(2*U*V+W)/a) * (t^2+t*b+e) * w := by
  have h0 := ha.trans_le hz
  have h₁ := hq.trans (mul_le_of_le_one_right (by positivity) hp')
  have h₂ : |q^2| ≤ U^2 * (t^2+t*b+e) * w := by
    rw [abs_pow,sq]
    exact (mul_le_mul h₁ hq (abs_nonneg _) (by positivity)).trans
      ((show U*t*(U*t*w) = U^2 * t^2 * w by ring).le.trans (by gcongr; linarith [mul_nonneg ht hb]))
  have h₃ : |2*q*x+y| ≤ (2*U*V+W) * (t^2+t*b+e) * w := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two)
      hx (abs_nonneg _) (by positivity)) hy).trans ?_
    calc
      _ = (2*U*V) * (t*b) * w + W * e * w := by ring
      _ ≤ (2*U*V) * (t^2+t*b+e) * w + W * (t^2+t*b+e) * w := by
        gcongr <;> linarith [sq_nonneg t,mul_nonneg ht hb]
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos h0]
  exact (add_le_add h₂ ((div_le_div_of_nonneg_right h₃ h0.le).trans (div_le_div_of_nonneg_left (by positivity) ha hz))).trans_eq (by ring)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ K R M C : ℝ} {A : D.Dynamics P ε} {n r m : ℕ} {f : Test}
  {c b e : ℕ → ℝ}

def rootJet (A : D.Dynamics P ε) (g μ : ℝ) (n r : ℕ) (f : Test) (m : ℕ) (z : E3) :=
  let q := rootSource D P.L (scalingDimension ε) f m z
  let x := rootRead A g μ (n+m) 1 z (reducedMark A g μ n r f m)
  let y := rootRead A g μ (n+m) 2 z (reducedEven A g μ n r f m)
  q^2 + (2*q*x+y) / bracket A g μ n r f m

def jetIntegrand (A : D.Dynamics P ε) (g μ : ℝ) (r : ℕ) (f : Test) (α : ℝ) (v : R3)
    (n m : ℕ) := rootIntegrand D ((P.L:ℝ)^m) α v (rootJet A g μ n r f m)

def jetDiff (A : D.Dynamics P ε) (g μ : ℝ) (r : ℕ) (f : Test) (α : ℝ) (v : R3)
    (n m q : ℕ) := ∫ z in Metric.closedBall (0:E3) q, jetIntegrand A g μ r f α v n m z

def infrared (A : D.Dynamics P ε) (g μ : ℝ) (r : ℕ) (f : Test) (α : ℝ) (v : R3)
    (n m : ℕ) := -(∫ z, jetIntegrand A g μ r f α v n m z)/2

def irPrice (A : D.Dynamics P ε) (R M C : ℝ) (f : Test) :=
  let U := (2:ℝ)^(R+1) * mass (f ∘ euclid)
  let a := Real.exp (-(varianceCost D M (testMass R M) / 2))
  U^2 + (2*U*(readCost A C 1 * 4)+readCost A C 2 * 4)/a

lemma irPrice_nn (A : D.Dynamics P ε) (R M C : ℝ) (f : Test) : 0 ≤ irPrice A R M C f := by
  have h : 0 ≤ mass (f ∘ euclid) := integral_nonneg fun _ => abs_nonneg _
  have := readCost_nn A C 1
  have := readCost_nn A C 2
  unfold irPrice; dsimp only; positivity

theorem RootControl.price (h : RootControl A g μ n r f K c b e)
    (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (ht : Terminal A g μ C (n+m)) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (z : E3) :
    |rootJet A g μ n r f m z| ≤ irPrice A R M C f *
      (((s P ε)^m)^2+(s P ε)^m*b m+e m) * spaceWeight z := by
  obtain ⟨hx,hy⟩ := h.2.2 m
  have h₁ := (ht.root_bound hx z le_rfl (by decide)).2
  have h₂ := (ht.root_bound hy z (by decide : 1 ≤ 2) (by decide)).2
  rw [← mul_assoc (readCost A C 1)] at h₁
  rw [← mul_assoc (readCost A C 2)] at h₂
  have hp : 0 ≤ mass (f ∘ euclid) := integral_nonneg fun _ => abs_nonneg _
  exact jet_price (by positivity) (mul_nonneg (readCost_nn _ _ _) (by norm_num))
    (mul_nonneg (readCost_nn _ _ _) (by norm_num)) (Real.exp_pos _)
    (terminal_floor hs hc hg n m hf hr) (h.1.nonneg _) (h.1.even_nonneg _)
    (pow_nonneg (budget A le_rfl).pos.le _) (spaceWeight_pos z).le
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (norm_nonneg _)))
    (rootSource_bound D P.odd.pos (scalingDimension ε) hf.1 m z) h₁ h₂

theorem RootControl.ir (h : RootControl A g μ n r f K c b e)
    (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (ht : Terminal A g μ C (n+m)) (he : C*ε < 1)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (α : ℝ) (v : R3) :
    Integrable (jetIntegrand A g μ r f α v n m) ∧
    Tendsto (fun q => -(jetDiff A g μ r f α v n m q) / 2) atTop (𝓝 (infrared A g μ r f α v n m)) ∧
    |infrared A g μ r f α v n m| ≤ (rootPrice D α v * irPrice A R M C f / 2) * (P.L:ℝ)^m *
      (((s P ε)^m)^2+(s P ε)^m*b m+e m) := by
  have hm : Measurable (rootJet A g μ n r f m) := by
    have hu := rootSource_meas D P.odd.pos (scalingDimension ε) hf.compact m
    exact (hu.pow_const 2).add ((((hu.const_mul 2).mul (ht.root_meas he hc _ 1)).add
      (ht.root_meas he hc _ 2)).div_const _)
  obtain ⟨hi,hv⟩ := root_integral D (one_le_pow₀ P.L1.le) α v hm (h.price hs hc hg ht hf hr)
  refine ⟨hi,root_exhaust hi,?_⟩
  rw [infrared,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right hv zero_le_two).trans_eq (by ring)

end
end ConformalPhi4.Limit
