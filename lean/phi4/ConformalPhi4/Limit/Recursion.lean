import ConformalPhi4.Limit.Decay
import ConformalPhi4.Limit.Bounds

/-! (4.2) 从有界初始段进入固定中心空间，直至任意终端 m。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open Abstract (Budget ScalarStep rate)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C K b c H R M T B J : ℝ} {A : D.Dynamics P ε} {n r : ℕ} {f : Test}

def s (P : Plan N) (ε : ℝ) := Abstract.shell P.L (scalingDimension ε)
def decay (P : Plan N) (ε : ℝ) := rate P.L (scalingDimension ε)

lemma budget (A : D.Dynamics P ε) (hJ : 1 ≤ J) : Budget J (s P ε) (decay P ε) := by
  have hl := zero_lt_one.trans P.L1
  exact ⟨hJ,Real.rpow_pos_of_pos hl _,
    Real.rpow_lt_rpow_of_exponent_lt P.L1 (lt_add_of_pos_right _ (by norm_num [Abstract.η])),
    Real.rpow_lt_one_of_one_lt_of_neg P.L1
      (by unfold Abstract.η; linarith [dim_lower A])⟩

def bracket (A : D.Dynamics P ε) (g μ : ℝ) (n r : ℕ) (f : Test) (m : ℕ) :=
  (terminal A g μ (n+m) (run A g μ n (blocks r) f (offset A n f) m)).re

theorem center_run (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (n : ℕ) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (ht : mass (f ∘ euclid) ≤ T) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    let d := r+1
    let j := fun i => sourceAt P.L (scalingDimension ε) (f ∘ euclid) (d+i)
    ∃ W : ℕ → Center A, normH (W 0) ≤ (H*T+C)^d * initialCost A M r ∧
      ∀ i, RealMark A (W i).val ∧ Located {origin 0} (j i) ∧ mass (j i) ≤ s P ε ^ i * T ∧
        (W (i+1)).val = step A g μ (n+d+i) (j i) (W i).val ∧
        read A g μ (n+d+i) (W i) = bracket A g μ n r f (d+i) ∧
        (W i).val = run A g μ n (blocks r) f (offset A n f) (d+i) := by
  intro d j
  obtain ⟨k,hk,hi,hv⟩ := shifted_unit hc he hs n hf hr
  have hj := (encloses_blocks hr hf.1).located hf.compact
  let w := propagate A g μ n (f ∘ euclid) (values k)
  have h (i : ℕ) : ∃ v : Center A, v.val = w (d+i) ∧ Located {origin 0} (j i) := by
    obtain ⟨u,hu,hw⟩ := propagate_input src sh hc n hi hj ht (d+i)
    have hd : r ≤ d+i := by unfold d; omega
    have hb := (region_small P.odd (by have := P.L180; omega) r (d+i)).1
    rw [Nat.sub_eq_zero_of_le hd] at hb
    have hb' : blocks 0 = {origin 0} := by
      have he : box (0:Volume.Grid) 0 = {0} := by
        ext x; simp [mem_box,funext_iff]
      rw [blocks,he,image_singleton]; rfl
    rw [hb'] at hb
    have hr' := (subset_singleton_iff.mp hb).resolve_left hw.1.1.1.ne_empty
    have ht' := hj.iterate P.odd (scalingDimension ε) (d+i)
    rw [hr'] at hw ht'
    rw [if_neg (by unfold d; omega : d+i ≠ 0)] at hw
    obtain ⟨v,hv⟩ := center_of_input hw
    exact ⟨v,hv.trans hu,ht'⟩
  choose W hW hj' using h
  refine ⟨W,?_,fun i => ⟨?_,hj' i,?_,?_,?_,?_⟩⟩
  · have hu := finite_steps src sh hc n hi hj ht hH hC d
    rw [if_neg (by unfold d; omega : d ≠ 0)] at hu
    have hT : 0 ≤ T := (integral_nonneg fun _ => abs_nonneg _).trans ht
    have h0 : 0 ≤ H*T+C := by positivity
    have h1 : 0 ≤ initialCost A M r := by unfold initialCost shiftCost unitCost; positivity
    have h2 : ENNReal.ofReal (normH (W 0) * base P) ≤
        ENNReal.ofReal ((H*T+C)^d * initialCost A M r) := by
      rw [← size_val,hW,Nat.add_zero,ENNReal.ofReal_mul (pow_nonneg h0 _),ENNReal.ofReal_pow h0]
      exact hu.trans (mul_le_mul_of_nonneg_left hv zero_le)
    exact (le_mul_of_one_le_right (normH_nonneg _) (one_le_two.trans (base_two P))).trans
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2)
  · rw [hW]
    unfold w
    rw [hk]
    exact real_propagate hc _ _ (fun X φ => real_unit hc n _ X _) _
  · have h := budget A le_rfl
    have hn : 0 ≤ mass (f ∘ euclid) := integral_nonneg fun _ => abs_nonneg _
    rw [show j i = sourceAt P.L (scalingDimension ε) (f ∘ euclid) (d+i) from rfl,
      sourceAt_mass P.odd.pos,pow_add,mul_comm (((P.L:ℝ)^(-scalingDimension ε)) ^ d),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hn
      (pow_le_one₀ h.pos.le h.sl.le)).trans ht) (pow_nonneg h.pos.le _)
  · rw [hW,hW]
    unfold w
    rw [← Nat.add_assoc d i,propagate,Nat.add_assoc n d i]
    rfl
  · unfold read bracket run
    rw [hW,Nat.add_assoc n d i]
    unfold w
    rw [hk]
  · rw [hW]; unfold w run; rw [hk]

def sourceConstant (H T : ℝ) := 32 + 32 * H * T

lemma scalar_numeric {t x y a d s δ r : ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T) (ht : t ≤ s*T) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hr : 513 * δ ≤ r) (hd : |d| ≤ 32*x)
    (hy : y ≤ 513*δ*x + H*t*(x+16*|a|)) :
    |a+d-a| ≤ 1 * sourceConstant H T * (2*x + s*|a|) ∧
      2*y ≤ r*(2*x) + sourceConstant H T * s * (|a|+2*x) := by
  unfold sourceConstant
  rw [add_sub_cancel_left]
  constructor
  · refine hd.trans ?_
    have hm : 32 ≤ 32+32*H*T := le_add_of_nonneg_right (by positivity)
    rw [one_mul]
    gcongr
    linarith [show 0 ≤ s*|a| by positivity]
  · have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hH)
      (show 0 ≤ x+16*|a| by positivity)
    have hv := mul_le_mul_of_nonneg_right hr hx
    linarith only [hy,he,hv,show 0 ≤ H*T*s*x by positivity,show 0 ≤ s*x by positivity,
      show 0 ≤ s*|a| by positivity]

set_option maxHeartbeats 1500000 in
theorem recursion (h : SingleFormula D P ε)
    (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (hp : ProjectionEstimate D P ε K c) (hr : D.RestBound P 10 ε b)
    (hc : A.Critical g μ) (hg : 0 < g) (he : P.A*ε ≤ 1)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hv : price P*ε ≤ Real.log 2)
    (hu : 27 * bulkCost A ≤ Real.log 2)
    (hend : ∀ i, Terminal A g μ B i) (hB : B*ε ≤ 1/4)
    (hl : 513 * loss P.L K b ε (scalingDimension ε) ≤ decay P ε)
    (n : ℕ) (hf : BoundedTest R M f) (hR : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T) :
    ∃ a d : ℕ → ℝ, ScalarStep (sourceConstant H T) (s P ε) (decay P ε) 1 a d ∧
      |a 0| + d 0 ≤ 2 * ((H*T+C)^(r+1) * initialCost A M r) ∧
      ∀ i, |bracket A g μ n r f (r+1+i) - a i| ≤ d i := by
  let l := r+1
  have hT : 0 ≤ T := (integral_nonneg fun _ => abs_nonneg _).trans ht
  obtain ⟨W,hW,hW'⟩ := center_run src sh hc he hs n hf hR ht hH hC
  have hz : SourceEstimate D P ε 0 H := fun A g m h n κ hκ B k hk j hj ht =>
    src A g m h n κ hκ B k hk j hj (ht.trans hT)
  obtain ⟨u,hi,hstep,h₀,_⟩ := neutral_path h hc hg he hs hu (n+l) hz sh
  have hbud := budget A le_rfl
  have hn := neutral_control hp hr hc he hK hb hs hv hend hB
    (by linarith [hbud.lt]) hi hstep h₀
  let a : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 0 fun i z =>
    z + change A g μ (n+l+i) (W i-z • u i) (u i)
  let d := fun i => 2 * normH (W i-a i • u i)
  have Hstep (i) :
      |a (i+1)-a i| ≤ 1 * sourceConstant H T * (d i + (s P ε)^i * |a i|) ∧
      d (i+1) ≤ decay P ε*d i + sourceConstant H T*(s P ε)^i*(|a i|+d i) := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hW' i
    have ht' := h₃.trans (mul_le_of_le_one_left hT (pow_le_one₀ hbud.pos.le hbud.sl.le))
    obtain ⟨h₅,h₆⟩ := scalar_step hp hr hc he hK hb hs hv src hH sh hT h₂ ht'
      h₁ (h₀ i).1 h₄ (hstep i) (hn i).1 (hn i).2 (a i)
    exact scalar_numeric hH hT h₃ (pow_nonneg hbud.pos.le _) (normH_nonneg _) hl h₅ h₆
  refine ⟨a,d,⟨fun i => mul_nonneg zero_le_two (normH_nonneg _),fun i => (Hstep i).1,
    fun i => (Hstep i).2⟩,?_,fun i => ?_⟩
  · simp only [d,show a 0 = 0 from rfl,zero_smul,sub_zero,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_left hW zero_le_two
  · have he' := ((hend (n+l+i)).center_bound (W i-a i • u i)).2
    rw [(hend _).read_sub,(h₀ i).2,mul_one,(hW' i).2.2.2.2.1] at he'
    exact he'

end
end ConformalPhi4.Limit
