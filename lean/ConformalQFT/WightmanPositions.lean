import ConformalQFT.WightmanGram

/-! Ordered positions and free translation gaps. The first insertion
needs one half-slab; two adjacent insertions need two half-slabs. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1150000
variable {n : ℕ} {r s : ℝ} {z : Points n} {x : Sites n}

def timeStep (r : ℝ) := wick (r • e₀)

@[simp] lemma wick_zero : wick 0 = 0 := by funext i; fin_cases i <;> simp [wick]
@[simp] lemma timeStep_zero : timeStep 0 = 0 := by simp [timeStep]
lemma wick_add (a b : R3) : wick (a+b) = wick a + wick b := by
  funext i
  fin_cases i <;> simp [wick,add_mul]
lemma wick_sub (a b : R3) : wick (a-b) = wick a - wick b := by
  funext i
  fin_cases i <;> simp [wick,sub_mul]
lemma timeStep_add (a b : ℝ) : timeStep (a+b) = timeStep a + timeStep b := by
  rw [timeStep,add_smul,wick_add]; rfl

@[fun_prop] lemma continuous_wick : Continuous wick := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [wick] <;> fun_prop
@[fun_prop] lemma continuous_step : Continuous timeStep :=
  continuous_wick.comp (continuous_id.smul continuous_const)

def buffer (n : ℕ) (r : ℝ) := {z : Points n |
  (∀ i, z i - timeStep r ∈ upper) ∧
    ∀ i j, i < j → z j-z i-timeStep (2*r) ∈ upper}

def euclideanBuffer (n : ℕ) (r : ℝ) := {x : Sites n |
  (∀ i, r < x i 0) ∧ ∀ i j, i < j → 2*r < x j 0-x i 0}

lemma buffer_open (n : ℕ) (r : ℝ) : IsOpen (buffer n r) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ i, w i - timeStep r ∈ upper :=
    eventually_all.mpr fun i => (((continuous_apply i).sub continuous_const).tendsto z).eventually
      (upper_open.mem_nhds (hz.1 i))
  have h₂ : ∀ᶠ w in 𝓝 z, ∀ i j, i < j → w j-w i-timeStep (2*r) ∈ upper := by
    simp only [eventually_all]
    intro i j hij
    exact (((continuous_apply j).sub (continuous_apply i) |>.sub continuous_const).tendsto z).eventually
      (upper_open.mem_nhds (hz.2 i j hij))
  exact h₁.and h₂

lemma buffer_mono (h : r ≤ s) : buffer n s ⊆ buffer n r := by
  have he {a b : ℝ} {w : TubePoint} (ha : a ≤ b) (hw : w-timeStep b ∈ upper) :
      w-timeStep a ∈ upper := by
    have ht : timeStep (b-a) ∈ closedUpper :=
      wick_mem_closed (by simpa using sub_nonneg.mpr ha)
    rw [show w-timeStep a = (w-timeStep b)+timeStep (b-a) by
      rw [show timeStep (b-a) = timeStep b - timeStep a by
        rw [eq_sub_iff_add_eq,← timeStep_add,sub_add_cancel]]; abel]
    exact upper_add hw ht
  exact fun _ hz => ⟨fun i => he h (hz.1 i),fun i j hij =>
    he (by linarith : 2*r ≤ 2*s) (hz.2 i j hij)⟩

lemma buffer_eventually (hz : z ∈ buffer n 0) :
    ∀ᶠ r : ℝ in 𝓝 (0:ℝ), z ∈ buffer n r := by
  have h₁ : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, z i - timeStep r ∈ upper :=
    eventually_all.mpr fun i =>
      ((continuous_const.sub continuous_step).tendsto 0).eventually (upper_open.mem_nhds (hz.1 i))
  refine h₁.and ?_
  simp only [eventually_all]
  intro i j hij
  exact ((show Continuous (fun r => z j-z i-timeStep (2*r)) by fun_prop).tendsto 0).eventually
    (upper_open.mem_nhds (hz.2 i j hij))

lemma wick_upper {x : R3} : wick x ∈ upper ↔ 0 < x 0 := by
  rw [upper_iff]
  simp [spatial,wick]

lemma wick_buffer : wick ∘ x ∈ buffer n r ↔ x ∈ euclideanBuffer n r := by
  simp only [buffer,euclideanBuffer,mem_ofPred,Function.comp_apply,timeStep,← wick_sub,
    wick_upper,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,e₀_time,mul_one,sub_pos]

lemma wick_ordered : wick ∘ x ∈ buffer n 0 ↔ positiveTimes x ∧ ordered x := by
  rw [wick_buffer]
  simp only [euclideanBuffer,mem_ofPred,positiveTimes,ordered,StrictMono,mul_zero,sub_pos]

lemma euclidean_conf (hr : 0 ≤ r) (hx : x ∈ euclideanBuffer n r) :
    x ∈ Conf (Fin n) R3 ∧ positiveTimes x ∧ ordered x := by
  have h := wick_ordered.mp (buffer_mono hr (wick_buffer.mpr hx))
  exact ⟨fun i j he => h.2.injective (congrArg (fun v : R3 => v 0) he),h⟩

def freeGaps (r : ℝ) : {n : ℕ} → Points n → Points n
  | 0,_ => Fin.elim0
  | _+1,z => Fin.cons (z 0-timeStep r)
      (fun i => z i.succ-z i.castSucc-timeStep (2*r))

def freeTimes (r : ℝ) : {n : ℕ} → Sites n → Sites n
  | 0,_ => Fin.elim0
  | _+1,x => Fin.cons (x 0-r • e₀)
      (fun i => x i.succ-x i.castSucc-(2*r) • e₀)

lemma freeGaps_mem (hz : z ∈ buffer n r) : freeGaps r z ∈ gaps n := by
  intro i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero => exact hz.1 0
    | succ i => simpa [freeGaps] using hz.2 i.castSucc i.succ Fin.castSucc_lt_succ

lemma freeGaps_wick (r : ℝ) (x : Sites n) : freeGaps r (wick ∘ x) = wick ∘ freeTimes r x := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases <;> simp [freeGaps,freeTimes,wick_sub,timeStep]

lemma freeTimes_positive (hx : x ∈ euclideanBuffer n r) : positiveTimes (freeTimes r x) := by
  have h := freeGaps_mem (wick_buffer.mpr hx)
  rw [freeGaps_wick] at h
  exact fun i => wick_upper.mp (h i)

lemma gaps_analytic (r : ℝ) (z : Points n) : AnalyticAt ℂ (freeGaps r) z := by
  have h {k : ℕ} (i : Fin k) (w : Points k) : AnalyticAt ℂ (fun v : Points k => v i) w :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => TubePoint) i).analyticAt _
  refine analyticAt_pi_iff.mpr fun i => ?_
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero => exact (h 0 z).sub (analyticAt_const (v := timeStep r))
    | succ i =>
      simp only [freeGaps,Fin.cons_succ]
      exact ((h i.succ z).sub (h i.castSucc z)).sub (analyticAt_const (v := timeStep (2*r)))

lemma locations_step (r : ℝ) (x : Sites (n+1)) (i : Fin n) :
    locations r x i.succ = locations r x i.castSucc + x i.succ + (2*r) • e₀ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [locations,Fin.cons_succ,Fin.cons_zero,Fin.castSucc_zero,Fin.tail]
      abel
    | succ i =>
      rw [locations,Fin.cons_succ,← Fin.succ_castSucc,Fin.cons_succ,ih]
      simp only [Fin.tail]
      abel

lemma locations_inverse (r : ℝ) (x : Sites n) : locations r (freeTimes r x) = x := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => simp [locations,freeTimes]
    | succ i ih =>
      rw [locations_step,ih,freeTimes,Fin.cons_succ]
      abel

end
end ConformalQFT.Spacetime.Wick
