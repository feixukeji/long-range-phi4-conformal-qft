import ConformalPhi4.Limit.Joint
import ConformalPhi4.CompetBd2

/-! 公共紧支、各阶偏导有界的族。只需把七阶球离散化到六阶，
不在检验函数空间中作不可验证的紧性假设。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Classical

def Tests (S : Set Test) : Prop :=
  (∃ K : Set R3, IsCompact K ∧ ∀ f ∈ S, tsupport f ⊆ K) ∧
    ∀ l : List (Fin 3), ∃ B : ℝ, ∀ f ∈ S, ∀ x, |(pw l (raw f) : E3 → ℝ) x| ≤ B

def Near (t : ℝ) (f g : Test) :=
  ∀ a ∈ mi 6, ∀ x, |(pa a (raw f) : E3 → ℝ) x - (pa a (raw g) : E3 → ℝ) x| ≤ t

variable {S : Set Test} {R M t : ℝ} {f g : Test}

lemma Near.symm (h : Near t f g) : Near t g f := fun a ha x => by
  rw [abs_sub_comm]; exact h a ha x

lemma BoundedTest.off (h : BoundedTest R M f) (x : E3) (hx : x ∉ Metric.closedBall 0 R)
    (a : Fin 3 → ℕ) : (pa a (raw f) : E3 → ℝ) x = 0 := by
  refine pa_loc Metric.isClosed_closedBall.isOpen_compl a (fun y hy => ?_) x hx
  apply image_eq_zero_of_notMem_tsupport (f := f) (x := euclid y)
  intro he
  have ht := Metric.mem_closedBall.mp (h.1 he)
  rw [dist_zero_right] at ht
  exact hy (Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => PiLp.norm_apply_le (euclid y) i)).trans ht))

lemma Tests.bounds (h : Tests S) : ∃ R M : ℝ, 0 < M ∧
    ∀ f ∈ S, BoundedTest R M f ∧ ∀ a ∈ mi 6, ∀ ν x, |(pd ν (pa a (raw f)) : E3 → ℝ) x| ≤ M := by
  obtain ⟨K,hK,hf⟩ := h.1
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:R3)
  choose B hb using h.2
  let c := fun a => |B (wd a)| + ∑ ν : Fin 3, |B (ν :: wd a)|
  let M := 1 + ∑ a ∈ mi 6, c a
  have hc (a) : 0 ≤ c a := by unfold c; positivity
  have hp : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => hc _)
  have hm (a) (ha : a ∈ mi 6) : c a ≤ M :=
    (Finset.single_le_sum (f := c) (fun _ _ => hc _) ha).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨R,M,hp,fun f h => ⟨⟨(hf _ h).trans hR,hp.le,fun a ha x => ?_⟩,fun a ha ν x => ?_⟩⟩
  · rw [pa_wd]
    exact (hb _ f h x).trans ((le_abs_self _).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hm a ha)))
  · rw [pa_wd,← pw_cons]
    exact (hb _ f h x).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun ν => |B (ν :: wd a)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ ν)).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hm a ha))))

theorem test_net (hp : 0 < M) (hb : ∀ f ∈ S, BoundedTest R M f ∧
    ∀ a ∈ mi 6, ∀ ν x, |(pd ν (pa a (raw f)) : E3 → ℝ) x| ≤ M) (ht : 0 < t) :
    ∃ s : Finset Test, (∀ g ∈ s, g ∈ S) ∧ ∀ f ∈ S, ∃ g ∈ s, Near t f g := by
  let δ := t / (12*M)
  obtain ⟨Y,_,hy,hy'⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:E3) R).totallyBounded δ (by unfold δ; positivity)
  let := hy.fintype
  let I := ↥(mi 6) × ↥Y
  let sample := fun f : Test => fun i : I => (pa i.1.val (raw f) : E3 → ℝ) i.2.val
  have hs : sample '' S ⊆ Metric.closedBall 0 M := by
    rintro _ ⟨f,hf,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hp.le).mpr fun i => (hb f hf).1.2.2 _ i.1.property _
  obtain ⟨V,hV,hv,hv'⟩ := Metric.finite_approx_of_totallyBounded
    ((isCompact_closedBall _ _).totallyBounded.subset hs) (t/2) (by positivity)
  let := hv.fintype
  choose G hG he using fun v : V => hV v.property
  refine ⟨Finset.univ.image G,?_,fun f hf => ?_⟩
  · intro g hg
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hg
    exact hG v
  obtain ⟨v,hv,hfv⟩ := Set.mem_iUnion₂.mp (hv' (Set.mem_image_of_mem sample hf))
  let z : V := ⟨v,hv⟩
  refine ⟨G z,Finset.mem_image_of_mem _ (Finset.mem_univ z),fun a ha x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall 0 R
  swap
  · rw [(hb _ hf).1.off _ hx,(hb _ (hG z)).1.off _ hx,sub_self,abs_zero]
    exact ht.le
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hy' hx)
  let i : I := (⟨a,ha⟩,⟨y,hy⟩)
  have hfy : |(pa a (raw f) : E3 → ℝ) y - (pa a (raw (G z)) : E3 → ℝ) y| ≤ t/2 := by
    have he' : dist (sample f) (sample (G z)) < t/2 := by rw [he z]; exact hfv
    rw [dist_eq_norm] at he'
    exact (norm_le_pi_norm (sample f - sample (G z)) i).trans he'.le
  have hu (g) (hg : g ∈ S) : |(pa a (raw g) : E3 → ℝ) x - (pa a (raw g) : E3 → ℝ) y| ≤ t/4 := by
    have hxy' := Metric.mem_ball.mp hxy
    rw [dist_eq_norm] at hxy'
    refine (Cpt.lip_conv convex_univ (fun ν y _ => (hb _ hg).2 a ha ν y)
      (Set.mem_univ y) (Set.mem_univ x)).trans ?_
    refine (mul_le_mul_of_nonneg_left hxy'.le (by positivity)).trans_eq ?_
    unfold δ; field_simp; ring
  have hu₁ := abs_le.mp (hu f hf)
  have hu₂ := abs_le.mp (hu _ (hG z))
  have hu₃ := abs_le.mp hfy
  rw [abs_le]
  constructor <;> linarith

lemma extrapolate (hf : BoundedTest R M f) (hg : BoundedTest R M g)
    (ht : 0 < t) (hd : Near t f g) : BoundedTest R (M+1) (g+t⁻¹ • (f-g)) := by
  have hraw : raw (g+t⁻¹ • (f-g)) = raw g+t⁻¹ • (raw f - raw g) := by
    ext; rfl
  refine ⟨?_,add_nonneg hg.2.1 zero_le_one,fun a ha x => ?_⟩
  · refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra hn
    have h₁ := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun h => hn (hf.1 h))
    have h₂ := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from fun h => hn (hg.1 h))
    exact hx (by simp [h₁,h₂])
  · rw [hraw,map_add,map_smul,map_sub]
    change |(pa a (raw g) : E3 → ℝ) x + t⁻¹ * ((pa a (raw f) : E3 → ℝ) x -
      (pa a (raw g) : E3 → ℝ) x)| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (hg.2.2 a ha x) ?_)
    rw [abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
    exact hd a ha x

end
end ConformalPhi4.Limit
