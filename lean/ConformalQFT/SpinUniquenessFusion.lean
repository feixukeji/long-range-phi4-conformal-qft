import ConformalQFT.SpinUniquenessPairing
import ConformalQFT.SpinUniquenessPartitions

/-! A strictly positive weight for the one-block partition at every
even degree. This follows by keeping just one angular pairing from one
term of the quartic expansion. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι]

def fused (ι : Type) : Subring (ι → Bit) :=
  ⨅ i, ⨅ j, (ev ι i).eqLocus (ev ι j)

omit [Fintype ι] in
lemma mem_fused (u : ι → Bit) : u ∈ fused ι ↔ ∀ i j, u i = u j := by
  simp only [fused,Subring.mem_iInf,RingHom.mem_eqLocus]
  rfl

lemma fused_even (h : Even (Fintype.card ι)) (u : ι → Bit) (hu : u ∈ fused ι) :
    ∑ i, u i = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl he => simp
  | inr he =>
    obtain ⟨i⟩ := he
    rw [Finset.sum_congr rfl (fun j _ => (mem_fused u).mp hu j i),Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,ZMod.natCast_eq_zero_iff_even.mpr h,zero_mul]

lemma fused_lower (h : Even (Fintype.card ι)) {b : ℝ} (hb : 0 < b) :
    ∃ K : Plane → ℝ, Continuous K ∧ (∀ v, 0 ≤ K v) ∧ (∀ v, 0 < radiusSq v → 0 < K v) ∧
      ∀ f, Tests ⊤ Finset.univ (ev ι) f → ∀ v, K v * (∑ r ∈ colors (fused ι), f r) ≤
        ∫ t in (0:ℝ)..(2 * Real.pi), ports (ev ι) f (turn t v) * Real.exp (b * quartic (turn t v)) := by
  obtain ⟨n,hn⟩ := h
  let e : ι ≃ Fin n × Fin 2 := Fintype.equivOfCardEq (by simp [hn,mul_two])
  let c := extra (ev ι) n
  let H := ⨅ i, (c i).eqLocus (c (cyclePair e i))
  have he (r) : r ∈ H ↔ r ∈ (⊤ : Subring ((ι → Bit) × (Fin n → Bit))) ∧
      ∀ i ∈ Finset.univ, c i r = c (cyclePair e i) r := by simp [H,Subring.mem_iInf]
  obtain ⟨K,hK,h0,hp,hk⟩ := pairing_bound Finset.univ c ⊤ H (cyclePair e)
    (cycle_involution e) (cycle_ne e) (fun _ _ => Finset.mem_univ _) he
  let pr := RingHom.fst (ι → Bit) (Fin n → Bit)
  have hm : H.map pr = fused ι := by
    ext u
    rw [mem_fused]
    have hmem (r) : r ∈ H ↔ (∀ i j, r.1 i = r.1 j) ∧ (∀ i j, r.1 i = r.2 j) := by
      rw [he,← cycle_condition e]
      simp [c]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ((hmem r).mp hr).1
    · intro hu
      exact ⟨(u,fun i => u (e.symm (i,0))),(hmem _).mpr ⟨hu,fun i j => hu i _⟩,rfl⟩
  let L := ((colors H).card:ℝ) / (colors (fused ι)).card
  have hA : 0 < ((colors H).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,(mem_colors _ _).mpr (zero_mem _)⟩)
  have hB : 0 < ((colors (fused ι)).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,(mem_colors _ _).mpr (zero_mem _)⟩)
  have hL : 0 < L := div_pos hA hB
  refine ⟨fun v => b^n / n.factorial * (K v * L),by fun_prop,
    fun v => mul_nonneg (by positivity) (mul_nonneg (h0 v) hL.le),
    fun v hv => mul_pos (by positivity) (mul_pos (hp v hv) hL),fun f hf v => ?_⟩
  refine le_trans ?_ (angular_exp_ge _ _ hf v hb.le n)
  rw [mul_assoc, mul_assoc (K v)]
  have ht : L * (∑ r ∈ colors (fused ι), f r) = ∑ r ∈ colors H, f r.1 := by
    have he' := map_sum H pr f
    rw [hm] at he'
    unfold L
    rw [div_mul_eq_mul_div,div_eq_iff hB.ne',mul_comm _ ((colors (fused ι)).card:ℝ)]
    exact he'.symm
  rw [ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu := hk _ (extra_test _ _ hf n) v
  rw [colors_top] at hu
  unfold ports
  rw [intervalIntegral.integral_finsetSum (fun r _ =>
    (show Continuous (fun t => f r.1 * ∏ i, turn t v (c i r)) from
      continuous_const.mul (continuous_finsetProd _ fun _ _ => turn_cont _ _)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  exact hu

lemma vertex_lower (a : ℝ) {g : ℝ} (hg : 0 < g) (h : Even (Fintype.card ι)) :
    ∃ ε > (0:ℝ), ∀ f, Tests ⊤ Finset.univ (ev ι) f →
      ε * (∑ r ∈ colors (fused ι), f r) ≤ ∑ r, f r * vertex a g r := by
  obtain ⟨K,hK,h0,hp,hk⟩ := fused_lower h (show 0 < 4*g by positivity)
  let D (v : Plane) := Real.exp (-2*a * radiusSq v - 6*g * radiusSq v ^ 2)
  let B (v : Plane) := min (D v * K v) (Real.exp (-radiusSq v))
  have hB : Continuous B := by unfold B D radiusSq; fun_prop
  have hn (v : Plane) : 0 ≤ B v := le_min
    (mul_nonneg (Real.exp_pos _).le (h0 v)) (Real.exp_pos _).le
  have hi : Integrable B := gaussian_integrable.mono' hB.aestronglyMeasurable (ae_of_all _ fun v =>
    (Real.norm_of_nonneg (hn v)).trans_le (min_le_right _ _))
  have hb : 0 < ∫ v, B v := integral_pos_of_integrable_nonneg_nonzero (x := 1)
    hB hi hn (ne_of_gt (lt_min (mul_pos (Real.exp_pos _) (hp 1 (by norm_num [radiusSq])))
      (Real.exp_pos _)))
  refine ⟨(∫ v, B v) / (2*Real.pi),by positivity,fun f hf => ?_⟩
  let F (v : Plane) := density a g v * ports (ev ι) f v
  have hc : Continuous F := (density_cont _ _).mul (ports_cont _ _)
  have he (v : Plane) : F v = ∑ r, f r * (density a g v * ∏ i, v (r i)) := by
    unfold F ports
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hr (r : ι → Bit) := (port_int a hg r).const_mul (f r)
  have hF : Integrable F := by
    rw [funext he]
    exact integrable_finsetSum _ fun r _ => hr r
  have he' : (∫ v, F v) = ∑ r, f r * vertex a g r := by
    simp_rw [he]
    rw [integral_finsetSum _ fun r _ => hr r]
    simp only [integral_const_mul,vertex]
  have ht := angular_identity hc hF
  rw [← he', div_mul_eq_mul_div,div_le_iff₀' (by positivity),← ht.2,← integral_mul_const]
  refine integral_mono (hi.mul_const _) ht.1 fun v => ?_
  have hh (t : ℝ) : F (turn t v) =
      D v * (ports (ev ι) f (turn t v) * Real.exp (4*g * quartic (turn t v))) := by
    unfold F density D
    rw [turn_radius,Real.exp_add]
    ring
  simp_rw [hh,intervalIntegral.integral_const_mul]
  have hnn := hf (fused ι) le_top (fused_even h)
  refine (mul_le_mul_of_nonneg_right (show B v ≤ D v * K v from min_le_left _ _) hnn).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk f hf v) (Real.exp_pos _).le

theorem vertex_fusion (a : ℝ) {g : ℝ} (hg : 0 < g) (h : Even (Fintype.card ι)) :
    ∃ (J : Type) (_ : Fintype J) (H : J → Subring (ι → Bit)) (w : J → ℝ),
      (∀ j, ∀ u ∈ H j, ∑ i, u i = 0) ∧ (∀ j, 0 ≤ w j) ∧
      (∃ j, H j = fused ι ∧ 0 < w j) ∧
      ∀ u, vertex a g u = ∑ j, w j * mask (H j) u := by
  obtain ⟨ε,hε,hl⟩ := vertex_lower a hg h
  have he (f : (ι → Bit) → ℝ)
      (hf : ∀ H : Subring (ι → Bit), (∀ u ∈ H, ∑ i, u i = 0) → 0 ≤ ∑ r ∈ colors H, f r) :
      0 ≤ ∑ r, f r * (vertex a g r - ε * mask (fused ι) r) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (f _) ε,← Finset.mul_sum,dot_mask]
    exact sub_nonneg.mpr (hl f (fun H _ hH => hf H hH))
  obtain ⟨J,hJ,H,w,hH,hw,hm⟩ := decompose (fun H : Subring (ι → Bit) =>
    ∀ u ∈ H, ∑ i, u i = 0) _ he
  refine ⟨Option J,inferInstance,fun j => j.elim (fused ι) H,fun j => j.elim ε w,
    ?_,?_,⟨none,rfl,hε⟩,fun u => ?_⟩
  · rintro (_|j)
    · exact fused_even h
    · exact hH j
  · rintro (_|j)
    · exact hε.le
    · exact hw j
  rw [Fintype.sum_option]
  exact (sub_eq_iff_eq_add'.mp (hm u))

end
end ConformalQFT.Lattice.Uniqueness.Tangle
