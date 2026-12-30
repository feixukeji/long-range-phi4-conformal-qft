import ConformalPhi4.Limit.ParityStep

/-! (4.4) 的实际 Source 序列。标量坐标用有限步公式固定，
便于下一步考察体轨道变化时的极限。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C K b c H R M T B J : ℝ} {A : D.Dynamics P ε} {n r : ℕ} {f : Test}

def seed (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) :=
  propagate A g μ n 0 (unitMark A g μ n {origin 0})

def scalar (A : D.Dynamics P ε) (g μ : ℝ) (n r : ℕ) (f : Test) : ℕ → ℝ
  | 0 => 0
  | i+1 =>
    let a := scalar A g μ n r f i
    let W := run A g μ n (blocks r) f (offset A n f) (r+1+i)
    let U := seed A g μ (n+(r+1)) i
    let t := n+(r+1)+i
    a + (amplitude A g μ t (W-a • U)).re / (amplitude A g μ t U).re

lemma unit_even (hc : A.Critical g μ) (n : ℕ) {w : Center A}
    (h : w.val = unitMark A g μ n {origin 0}) : symPart A w = w := by
  apply Subtype.ext
  funext X φ
  rw [even_eval,h]
  have hk (Y) : readAt A (A.bulkInput g μ n) (-φ) Y = readAt A (A.bulkInput g μ n) φ Y := by
    unfold readAt
    split
    · rw [map_neg]
      exact stepInputK_neg (hc.adm n).support (hc.adm n).symmetry _ _ _
    · rfl
  have hv (Y) : readAt A (potentialAt A g μ n) (-φ) Y = readAt A (potentialAt A g μ n) φ Y := by
    unfold readAt
    split
    · rw [map_neg]
      exact potential_neg MeasurableSet.univ _ _ _ _
    · rfl
  simp only [unitMark,funext hk,hv]
  ring

lemma even_neutral (hc : A.Critical g μ) (he : P.A*ε ≤ 1)
    {u : ℕ → Center A} (hstep : ∀ i, (u (i+1)).val = step A g μ (n+i) 0 (u i).val)
    (hu : ∀ i, (u i).val = seed A g μ n i) (i : ℕ) : symPart A (u i) = u i := by
  induction i with
  | zero => exact unit_even hc n (hu 0)
  | succ i ih =>
    apply Subtype.ext
    rw [even_step (w := u i) (v := u (i+1)) hc he (hstep i),ih,hstep]

def parityConstant (H T : ℝ) := sourceConstant H T + 32*H*T^2

lemma parity_numeric {t x e y a d s δ r : ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T) (ht : t ≤ s*T) (ht' : 0 ≤ t)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (he : 0 ≤ e) (hr : 513 * δ ≤ r)
    (hd : |d| ≤ 32*e)
    (hy : y ≤ 513*δ*e + (H*t*x+16*H*t^2*|a|)) :
    |a+d-a| ≤ parityConstant H T * (2*e + s*(2*x)+s^2*|a|) ∧
      2*y ≤ r*(2*e) + parityConstant H T * (s*(2*x)+s^2*|a|) := by
  have h₁ : 32 ≤ parityConstant H T := by
    unfold parityConstant sourceConstant; exact le_trans
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have h₂ : H*T ≤ parityConstant H T := by
    unfold parityConstant sourceConstant
    linarith [mul_nonneg hH hT,show 0 ≤ H*T^2 by positivity]
  have h₃ : 32*H*T^2 ≤ parityConstant H T := le_add_of_nonneg_left
    (by unfold sourceConstant; positivity)
  rw [add_sub_cancel_left]
  constructor
  · refine hd.trans (mul_le_mul h₁ ?_ he (by linarith))
    linarith [show 0 ≤ s*x by positivity,show 0 ≤ s^2*|a| by positivity]
  · have h₄ := mul_le_mul_of_nonneg_right ht (show 0 ≤ H*x by positivity)
    have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht' ht 2) (show 0 ≤ H*|a| by positivity)
    have h₆ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ s*x by positivity)
    have h₇ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ s^2*|a| by positivity)
    linarith only [hy,h₄,h₅,h₆,h₇,mul_le_mul_of_nonneg_right hr he]

set_option maxHeartbeats 1800000 in
theorem parity_run (h : SingleFormula D P ε)
    (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (hp : ProjectionEstimate D P ε K c) (hr : D.RestBound P 10 ε b)
    (hc : A.Critical g μ) (hg : 0 < g) (he : P.A*ε ≤ 1)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hv : price P*ε ≤ Real.log 2)
    (hu : 27 * bulkCost A ≤ Real.log 2)
    (hend : ∀ i, Terminal A g μ B i) (hB : B*ε ≤ 1/4)
    (hl : 513 * loss P.L K b ε (scalingDimension ε) ≤ decay P ε)
    (hl' : 513 * loss P.L K b ε (2*scalingDimension ε) ≤ decay P ε * s P ε)
    (n : ℕ) (hf : BoundedTest R M f) (hR : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T) :
    let a := scalar A g μ n r f
    ∃ d e : ℕ → ℝ, Abstract.Source (parityConstant H T) (s P ε) (decay P ε) a d e ∧
      |a 0| + d 0 ≤ 2 * ((H*T+C)^(r+1) * initialCost A M r) ∧
      ∀ i, |bracket A g μ n r f (r+1+i) - a i| ≤ e i ∧
        1/8 ≤ (amplitude A g μ (n+(r+1)+i) (seed A g μ (n+(r+1)) i)).re ∧
        ∃ x : Center A, x.val = run A g μ n (blocks r) f (offset A n f) (r+1+i) -
          a i • seed A g μ (n+(r+1)) i ∧ d i = 2*normH x ∧ e i = 2*normH (symPart A x) := by
  intro a
  let l := r+1
  have hT : 0 ≤ T := (integral_nonneg fun _ => abs_nonneg _).trans ht
  obtain ⟨W,hW,hW'⟩ := center_run src sh hc he hs n hf hR ht hH hC
  have hz : SourceEstimate D P ε 0 H := fun A g m h n κ hκ B k hk j hj ht =>
    src A g m h n κ hκ B k hk j hj (ht.trans hT)
  obtain ⟨u,hi,hstep,h₀,hu'⟩ := neutral_path h hc hg he hs hu (n+l) hz sh
  have heven := even_neutral hc he hstep hu'
  have hbud := budget A le_rfl
  have hn := neutral_control hp hr hc he hK hb hs hv hend hB
    (by linarith [hbud.lt]) hi hstep h₀
  let x := fun i => W i-a i • u i
  let d := fun i => 2 * normH (x i)
  let e := fun i => 2 * normH (symPart A (x i))
  have ha (i) : a (i+1) = a i + change A g μ (n+l+i) (x i) (u i) := by
    unfold change amp x
    change a (i+1) = a i + (amplitude _ _ _ _ ((W i).val - a i • (u i).val)).re /
      (amplitude _ _ _ _ (u i).val).re
    rw [(hW' i).2.2.2.2.2,hu']
    exact scalar.eq_2 ..
  have hJ : sourceConstant H T ≤ parityConstant H T := le_add_of_nonneg_right (by positivity)
  have hstep' (i) :
      (|a (i+1)-a i| ≤ 1 * parityConstant H T * (d i + (s P ε)^i * |a i|) ∧
        d (i+1) ≤ decay P ε*d i + parityConstant H T*(s P ε)^i*(|a i|+d i)) ∧
      (|a (i+1)-a i| ≤ parityConstant H T * (e i + (s P ε)^i*d i + ((s P ε)^i)^2*|a i|) ∧
        e (i+1) ≤ decay P ε*s P ε*e i + parityConstant H T*((s P ε)^i*d i + ((s P ε)^i)^2*|a i|)) := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hW' i
    have ht' := h₃.trans (mul_le_of_le_one_left hT (pow_le_one₀ hbud.pos.le hbud.sl.le))
    obtain ⟨h₅,h₆⟩ := scalar_step hp hr hc he hK hb hs hv src hH sh hT h₂ ht'
      h₁ (h₀ i).1 h₄ (hstep i) (hn i).1 (hn i).2 (a i)
    obtain ⟨h₇,h₈⟩ := parity_step hp hr hc he hK hb hs hv src hH sh hT h₂ ht'
      h₁ (h₀ i).1 (heven i) (heven (i+1)) h₄ (hstep i) (hn i).1 (hn i).2 (a i)
    have hsi := pow_nonneg hbud.pos.le i
    have hx := normH_nonneg (x i)
    have hpair := scalar_numeric hH hT h₃ hsi hx hl h₅ h₆
    have hpar := parity_numeric hH hT h₃ (integral_nonneg fun _ => abs_nonneg _)
      hsi hx (normH_nonneg _) hl' h₇ h₈
    unfold e d
    simp only [x,ha i]
    refine ⟨⟨hpair.1.trans ?_,hpair.2.trans ?_⟩,hpar⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ zero_le_one) (by
        have := normH_nonneg (W i-a i • u i); positivity)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hJ hsi) (by have := normH_nonneg (W i-a i • u i); positivity))
  refine ⟨d,e,⟨⟨fun i => mul_nonneg zero_le_two (normH_nonneg _),fun i => (hstep' i).1.1,
    fun i => (hstep' i).1.2⟩,fun i => mul_nonneg zero_le_two (normH_nonneg _),
    fun i => mul_le_mul_of_nonneg_left (even_norm _) zero_le_two,
    fun i => (hstep' i).2.1,fun i => (hstep' i).2.2⟩,?_,fun i => ?_⟩
  · simp only [d,x,show a 0 = 0 from rfl,zero_smul,sub_zero,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_left hW zero_le_two
  · have he' := ((hend (n+l+i)).center_bound (symPart A (x i))).2
    unfold x at he'
    rw [even_read,(hend _).read_sub,(h₀ i).2,mul_one,(hW' i).2.2.2.2.1] at he'
    refine ⟨he',?_,x i,?_,rfl,rfl⟩
    · have h := (hn i).2
      rw [amp,hu'] at h
      exact h
    · change (W i).val - a i • (u i).val = _
      rw [(hW' i).2.2.2.2.2,hu']
      rfl

end
end ConformalPhi4.Limit
