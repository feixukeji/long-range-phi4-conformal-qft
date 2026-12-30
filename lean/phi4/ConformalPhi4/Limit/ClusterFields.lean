import ConformalPhi4.Limit.Clustering

open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (v1 v2 NN)
variable {γ : ℕ → Measure Sm} {W W₀ : ℕ → Sm → ℝ} {F G : ℝ → ℝ → ℝ} {t Z : ℝ}

def PairCluster (γ : ℕ → Measure Sm) (W W₀ : ℕ → Sm → ℝ) (t Z : ℝ) (F : ℝ → ℝ → ℝ) :=
  PairLimit γ W F ∧ PairLimit γ W₀ F ∧ ClusterAt t Z
    (fun x y => localLimit γ W (atPair F x y) - localLimit γ W₀ (atPair F x y))

lemma PairLimit.sum_limit (h : PairLimit γ W F) (h' : PairLimit γ W G) (x y : E3) :
    localLimit γ W (atPair (fun r s => F r s + G r s) x y) =
      localLimit γ W (atPair F x y) + localLimit γ W (atPair G x y) := by
  refine tendsto_nhds_unique ((h.add h').tendsto x y)
    (((h.tendsto x y).add (h'.tendsto x y)).congr fun q => ?_)
  simp only [sample,avg,atPair,mul_add,← add_div]
  exact congrArg (· / (∫ φ, W q φ ∂γ q)) (integral_add (h.1 q x y) (h'.1 q x y)).symm

lemma PairLimit.mul_limit (h : PairLimit γ W F) (a : ℝ) (x y : E3) :
    localLimit γ W (atPair (fun r s => a * F r s) x y) = a * localLimit γ W (atPair F x y) := by
  refine tendsto_nhds_unique ((h.mul a).tendsto x y) (((h.tendsto x y).const_mul a).congr fun q => ?_)
  simp only [sample,avg,atPair,mul_left_comm (W q _) a,integral_const_mul,mul_div_assoc]

lemma PairCluster.add (h : PairCluster γ W W₀ t Z F) (h' : PairCluster γ W W₀ t Z G) :
    PairCluster γ W W₀ t Z (fun r s => F r s + G r s) := by
  obtain ⟨B,hB,hb⟩ := h.2.2
  obtain ⟨C,hC,hc⟩ := h'.2.2
  refine ⟨h.1.add h'.1,h.2.1.add h'.2.1,B+C,add_nonneg hB hC,fun x y hxy => ?_⟩
  dsimp only
  rw [h.1.sum_limit h'.1,h.2.1.sum_limit h'.2.1,add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hb x y hxy) (hc x y hxy))

lemma PairCluster.mul (h : PairCluster γ W W₀ t Z F) (a : ℝ) :
    PairCluster γ W W₀ t Z (fun r s => a * F r s) := by
  obtain ⟨B,hB,hb⟩ := h.2.2
  refine ⟨h.1.mul a,h.2.1.mul a,|a| * B,by positivity,fun x y hxy => ?_⟩
  dsimp only
  rw [h.1.mul_limit,h.2.1.mul_limit,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x y hxy) (abs_nonneg _)

def ClusterSix (γ : ℕ → Measure Sm) (W W₀ : ℕ → Sm → ℝ) (t Z : ℝ) :=
  ∀ (j k : ℕ), j+k ≤ 6 → PairCluster γ W W₀ t Z (fun x y => x^j * y^k)

lemma ClusterSix.second (h : ClusterSix γ W W₀ t Z) (g μ c : ℝ) :
    PairCluster γ W W₀ t Z (fun x _ => v2 g μ c x) := by
  have hp := ((h 2 0 (by decide)).mul (12*g)).add ((h 0 0 (by decide)).mul (2*μ-12*g*c))
  convert! hp using 1
  funext x y; unfold v2; ring

lemma ClusterSix.transport (h : ClusterSix γ W W₀ t Z) (Δ g μ c : ℝ) :
    PairCluster γ W W₀ t Z (fun x _ => NN Δ g μ c x) := by
  let a := (4*Δ-3)*g
  let b := (2*Δ-3)*μ
  have hp := (((h 4 0 (by decide)).mul a).add ((h 2 0 (by decide)).mul (b-6*c*a))).add
    ((h 0 0 (by decide)).mul (3*c^2*a-c*b))
  convert! hp using 1
  funext x y; unfold NN a b; ring

lemma ClusterSix.pair (h : ClusterSix γ W W₀ t Z) (g μ c : ℝ) :
    PairCluster γ W W₀ t Z (fun x y => v1 g μ c x * v1 g μ c y) := by
  let a := 4*g
  let b := 2*μ-12*g*c
  have hp := (((h 3 3 (by decide)).mul (a*a)).add
    (((h 3 1 (by decide)).add (h 1 3 (by decide))).mul (a*b))).add ((h 1 1 (by decide)).mul (b*b))
  convert! hp using 1
  funext x y; unfold v1 a b; ring

lemma ClusterSix.fields (h : ClusterSix γ W W₀ t Z) (Δ g μ c : ℝ) :
    let r := Limit.fields γ W W₀ Δ g μ c
    ClusterAt t Z (fun x _ => r.N x) ∧ ClusterAt t Z (fun x _ => r.H x) ∧
      ClusterAt t Z (fun x y => r.Q (x,y)) :=
  ⟨(h.transport Δ g μ c).2.2,(h.second g μ c).2.2,(h.pair g μ c).2.2⟩

end
end ConformalPhi4.Limit
