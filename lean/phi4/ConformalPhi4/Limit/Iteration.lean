import ConformalPhi4.Limit.StepLimit

/-! 固定任意有限步数，对所有临界裸耦合及起始深度作共同的极限。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M T C H K : ℝ} {A : D.Dynamics P ε} {X B : Finset Blk} {j : E3 → ℝ}
  {w : Index A → Data A} {r : ℕ} {f : Test}

lemma origin_region (P : Plan N) (h : origin 0 ∈ B) (k : ℕ) :
    origin 0 ∈ regionAt P.L B k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hu : up (L := P.L) (origin 0) = origin 1 := by
      have he := center_cover P
      rw [cover,image_singleton] at he
      exact singleton_injective he
    rw [regionAt_succ]
    have h₁ := mem_image_of_mem (blockAtLayer 0) (mem_image_of_mem (up (L := P.L)) ih)
    rw [hu] at h₁; exact h₁

def steps (A : D.Dynamics P ε) (d : ℕ) (j : E3 → ℝ) (w : Index A → Data A) (k : ℕ) (i : Index A) :=
  propagate A i.2.val.1 i.2.val.2 (i.1+d) j (w i) k

set_option maxHeartbeats 1000000 in
theorem steps_limit (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (he : P.A*ε ≤ 1) (hw : Controlled A w)
    (hb : origin 0 ∈ B) (hj : Located B j) (ht : mass j ≤ T) (hH : 0 ≤ H) (hC : 0 ≤ C)
    {U : ℝ} (hU : 0 ≤ U)
    (hi : ∀ i, ∃ k : Family A, values k = w i ∧ Volume.Input A (2*P.κ) B k ∧
      large A 0 0 (2*P.κ) (values k) ≤ ENNReal.ofReal U)
    (d k : ℕ) : Controlled A (steps A d j w k) := by
  have hT : 0 ≤ T := (integral_nonneg fun _ => abs_nonneg _).trans ht
  have h (t : ℕ) (i : Index A) :
      AtMark A 0 (regionAt P.L B t) (steps A d j w t i) ∧
        large A 0 0 (if t = 0 then 2*P.κ else P.κ) (steps A d j w t i) ≤
          ENNReal.ofReal ((H*T+C)^t * U) := by
    obtain ⟨K,hK,hk,hb⟩ := hi i
    unfold steps
    rw [← hK]
    obtain ⟨u,hu,hs⟩ := propagate_input src sh i.2.property.1 (i.1+d) hk hj ht t
    refine ⟨hu ▸ hs.2.1,?_⟩
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
    exact (finite_steps src sh i.2.property.1 (i.1+d) hk hj ht hH hC t).trans
      (mul_le_mul_of_nonneg_left hb zero_le)
  induction k with
  | zero => exact hw
  | succ k ih =>
    have h₀ (i) := (h (k+1) i).1
    refine controlled_of_bound (fun i => (h₀ i).2.2) (fun i => (h₀ i).1)
      (B := (H*T+C)^(k+1)*U) (by positivity)
      (fun i => by simpa only [if_neg (Nat.succ_ne_zero k)] using (h (k+1) i).2) ?_
    intro X _ φ
    have ha (i Y) (hy : origin 0 ∉ Y) := (h k i).1.2.1 Y
      (fun h' => hy (h' (origin_region P hb k)))
    refine (step_limit he ih ha (d+k) (hj.iterate P.odd (scalingDimension ε) k).1 X φ).congr fun i => ?_
    unfold steps
    rw [propagate,← Nat.add_assoc i.1 d k]; rfl

def sources (A : D.Dynamics P ε) (r : ℕ) (f : Test) (k : ℕ) (i : Index A) :=
  run A i.2.val.1 i.2.val.2 i.1 (blocks r) f (offset A i.1 f) k

def units (A : D.Dynamics P ε) (d k : ℕ) (i : Index A) :=
  seed A i.2.val.1 i.2.val.2 (i.1+d) k

theorem sources_limit (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (he : P.A*ε ≤ 1) (hs : P.starCost*ε^(9/4:ℝ) ≤ 1)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (k : ℕ) : Controlled A (sources A r f k) := by
  have hb : origin 0 ∈ blocks r := mem_blocks.mpr fun _ => by simp
  exact steps_limit src sh he (first_controlled A he hf hr) hb
    ((encloses_blocks hr hf.1).located hf.compact) ht hH hC
    (U := initialCost A M r) (by unfold initialCost shiftCost unitCost; positivity)
    (fun i => shifted_unit i.2.property.1 he hs i.1 hf hr) 0 k

theorem units_limit (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (he : P.A*ε ≤ 1) (hs : P.starCost*ε^(9/4:ℝ) ≤ 1)
    (hu : 27 * bulkCost A ≤ Real.log 2)
    (hT : 0 ≤ T) (hH : 0 ≤ H) (hC : 0 ≤ C) (d k : ℕ) :
    Controlled A (units A d k) := by
  let w := fun i : Index A => unitMark A i.2.val.1 i.2.val.2 (i.1+d) {origin 0}
  have h (i : Index A) := unit_bound i.2.property.1 he (i.1+d) (center_poly P 0)
  let B := unitCost P.L {origin 0} (bulkCost A)
  have hb : 0 ≤ B := by unfold B unitCost; positivity
  have hw : Controlled A w := controlled_of_bound
    (fun i => (h i).1.2.2) (fun i => (h i).1.1) hb (fun i => (h i).2)
    (fun X _ φ => unit_limit A d _ X φ)
  refine steps_limit src sh he hw (mem_singleton_self _) (located_zero _) (by simpa [mass] using hT)
    hH hC hb (fun i => ?_) d k
  obtain ⟨v,hv,_⟩ := neutral_start i.2.property.1 he hs hu (i.1+d)
  have heq : values (A.representative v) = w i := (Dynamics.rep_eq v).trans hv
  exact ⟨_,heq,(center_input v).enlarged,by rw [heq]; exact
    (large_anti (by linarith [P.κp] : P.κ ≤ 2*P.κ) _ _ _).trans (h i).2⟩

lemma Controlled.integral (h : Controlled A w) (hx : Layer X) :
    (∀ i, Integrable (fun ζ => w i X (restrict A X ζ)) A.J.M.P) ∧
    Converges A (fun i => ∫ ζ, w i X (restrict A X ζ) ∂A.J.M.P) := by
  obtain ⟨B,_,hb⟩ := (h X hx).2.2 0
  simp only [add_zero] at hb
  have hm (i) := h.meas hx 0 i
  simp only [add_zero] at hm
  have hi : Integrable (fun ζ => B * major A X ζ) A.J.M.P :=
    (A.local_est.largeReg_double P.κp.le hx A.alpha_nonneg).const_mul B
  exact ⟨fun i => hi.mono' (hm i).aestronglyMeasurable (Eventually.of_forall (hb i)),
    Converges.integral (fun _ => (h X hx).2.1 _) (fun i => (hm i).aestronglyMeasurable) hi hb⟩

theorem amplitude_limit (h : Controlled A w) (k : ℕ) :
    Converges A fun i => amplitude A i.2.val.1 i.2.val.2 (i.1+k) (w i) := by
  unfold amplitude coefficient
  refine Converges.sum _ fun X hx => ?_
  have hl : Layer X := fun x h => kids_level P.odd (i := 0) (center_poly P 1).2 x
    (mem_powerset.mp (mem_filter.mp hx).1 h)
  exact (h.integral hl).2.mul (potential_limit (g_limit A k) (m_limit A k) _ _).cexp

lemma amplitude_sub {v : Index A → Data A} (hw : Controlled A w) (hv : Controlled A v)
    (i : Index A) (k : ℕ) (c : ℝ) :
    let F := amplitude A i.2.val.1 i.2.val.2 k
    F (w i-c • v i) = F (w i) - c • F (v i) := by
  intro F
  unfold F amplitude
  rw [Finset.smul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun X hx => ?_
  have hl : Layer X := fun x h => kids_level P.odd (i := 0) (center_poly P 1).2 x
    (mem_powerset.mp (mem_filter.mp hx).1 h)
  have hi := integral_sub ((hw.integral hl).1 i) (((hv.integral hl).1 i).smul c)
  simp only [Pi.smul_apply,integral_smul,restrict] at hi
  simp only [coefficient,Pi.sub_apply,Pi.smul_apply]
  rw [hi,sub_mul,smul_mul_assoc]

end
end ConformalPhi4.Limit
