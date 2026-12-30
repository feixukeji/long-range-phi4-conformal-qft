import ConformalPhi4.Limit.Flip

/-! 奇偶投影的幅度、读数与带源差。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ H R : ℝ} {A : D.Dynamics P ε} {j : E3 → ℝ}
  {w v : Center A} {n : ℕ}

abbrev symPart (A : D.Dynamics P ε) : Center A →ₗ[ℝ] Center A :=
  even (h := A.S.rg.h) (t := A.S.rg.t) (κ := P.κ) (y := origin 0)
    (L := P.L) (σ := A.S.rg.σ) (hσ := A.S.rg.hσ)

abbrev turn (A : D.Dynamics P ε) : Center A →ₗ[ℝ] Center A :=
  flip (h := A.S.rg.h) (t := A.S.rg.t) (κ := P.κ) (y := origin 0)
    (L := P.L) (σ := A.S.rg.σ) (hσ := A.S.rg.hσ)

lemma even_as_sum (w : Center A) :
    symPart A w = (1/2:ℝ) • w + (1/2:ℝ) • turn A w := smul_add (1/2:ℝ) w (turn A w)

lemma even_norm (w : Center A) : normH ((symPart A) w) ≤ normH w := by
  have he : normH (turn A w) ≤ normH w :=
    div_le_div_of_nonneg_right (flip_size_le w) (base_pos P).le
  rw [even_as_sum]
  refine (normH_add ..).trans ?_
  rw [normH_smul,normH_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

lemma even_eval (w : Center A) (X) (φ) :
    ((symPart A) w).val X φ = (w.val X φ + w.val X (-φ))/2 := by
  change (1/2:ℝ) • (w.val X φ + w.val X (-φ)) = _
  rw [Complex.real_smul]; push_cast; ring

lemma even_parity (w : Center A) : Parity A 1 ((symPart A) w).val := by
  intro X φ
  rw [even_eval,even_eval,neg_neg,add_comm,one_mul]

lemma even_real (h : RealMark A w.val) : RealMark A ((symPart A) w).val := by
  intro X φ
  rw [even_eval,map_div₀,map_add,h,h,map_ofNat]

lemma even_read (g μ : ℝ) (n : ℕ) (w : Center A) :
    read A g μ n ((symPart A) w) = read A g μ n w := by
  have he (X) : ((symPart A) w).val X 0 = w.val X 0 := by rw [even_eval,neg_zero]; ring
  simp only [read,terminal,he]

lemma integrable_eval (w : Center A) (X : Finset Blk) (hx : Layer X) :
    Integrable (fun ζ => w.val X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)) A.J.M.P := by
  have hi := (A.local_est.regulator X 0 hx 0).1
  simp only [add_zero] at hi
  obtain ⟨K,hK⟩ := (Anchored.spec w).regular X
  have hm : Measurable (fun ζ => w.val X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)) := by
    rw [← hK]; exact activity_restrictSmooth_measurable K
  exact (hi.const_mul (localSize w X)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ζ => local_value w (X := X) (restrictSmooth _ _ X ζ))

theorem even_amp (g μ : ℝ) (n : ℕ) (w : Center A) :
    amp A g μ n ((symPart A) w) = amp A g μ n w := by
  unfold amp amplitude
  apply congrArg Complex.re
  refine sum_congr rfl fun X hx => ?_
  let U := fun ζ => w.val X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)
  have hi : Integrable U A.J.M.P := integrable_eval w X fun x h =>
    kids_level P.odd (i := 0) (center_poly P 1).2 x (mem_powerset.mp (mem_filter.mp hx).1 h)
  have hm : Measurable (fun ζ : Sm => -ζ) := measurable_neg
  have he : Integrable (fun ζ => U (-ζ)) A.J.M.P := by
    have h : Integrable U (A.J.M.P.map (fun ζ => -ζ)) := by
      rw [A.J.M.neg_invariant]; exact hi
    exact h.comp_measurable hm
  have hq (ζ) : ((symPart A) w).val X (restrictSmooth _ _ X ζ) = (U ζ + U (-ζ))/2 := by
    rw [even_eval]; unfold U; rw [map_neg]
  unfold coefficient
  simp only [hq]
  rw [integral_div,integral_add hi he,← integral_flip A.J.M U]
  unfold U
  ring

set_option maxHeartbeats 1200000 in
lemma flip_step (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hv : v.val = step A g μ n 0 w.val) :
    (turn A v).val = step A g μ n 0 (turn A w).val := by
  obtain ⟨K,T,hK,hT⟩ := center_line hc he n w
  obtain ⟨K',T',hK',hT'⟩ := center_line hc he n (turn A w)
  have h₁ (X) (φ) : K X (-φ) = K' X φ := by
    exact (congrFun (congrFun hK X) (-φ)).trans ((stepInputK_neg (hc.adm n).support
      (hc.adm n).symmetry (A.J.D.C : E3 → ℝ) X φ).trans (congrFun (congrFun hK' X) φ).symm)
  have h₂ (X) (φ) : A.representative w X (-φ) = (1:ℂ) * A.representative (turn A w) X φ :=
    (congrFun (congrFun (Dynamics.rep_eq w) X) (-φ)).trans
      ((congrFun (congrFun (Dynamics.rep_eq (turn A w)) X) φ).symm.trans (one_mul _).symm)
  have h₃ : (turn A v).val = step A g μ n 0 (turn A w).val := by
    change flipData v.val = _
    rw [hv,step,step,hT,hT']
    exact flip_relabel (fun X _ φ => (marked_flip T T' h₁ h₂ X φ).trans (one_mul _)) P.odd.pos
  exact h₃

lemma even_step (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hv : v.val = step A g μ n 0 w.val) :
    (symPart A v).val = step A g μ n 0 (symPart A w).val := by
  rw [even_as_sum,even_as_sum,sourced_linear hc he n (located_zero ∅).1]
  change (1/2:ℝ) • v.val + (1/2:ℝ) • (turn A v).val = _
  exact congrArg₂ (· + ·) (congrArg ((1/2:ℝ) • ·) hv)
    (congrArg ((1/2:ℝ) • ·) (flip_step (w := w) (v := v) hc he hv))

set_option maxHeartbeats 900000 in
lemma even_cost (src : SourceEstimate D P ε R H) (hc : A.Critical g μ) (n : ℕ)
    (w x y : Center A) (hw : (symPart A) w = w)
    (hx : x.val = step A g μ n j w.val) (hy : y.val = step A g μ n 0 w.val)
    (hj : Located {origin 0} j) (ht : mass j ≤ R) (hH : 0 ≤ H) :
    normH ((symPart A) (x-y)) ≤ H * (mass j)^2 * normH w := by
  have h := src A g μ hc n _ (Or.inl rfl) _ _ (center_input w)
  unfold values at h
  rw [Dynamics.rep_eq] at h
  obtain ⟨h₁,_,hp⟩ := h j hj ht
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  have h₂ := (h 0 (located_zero _) (by simpa [mass] using hm.trans ht)).1
  let F := oneMark A g μ n j w.val - oneMark A g μ n 0 w.val
  have hr (X) (_ : IsPoly P.L 1 X) : ContDiff ℝ 9 (part A 1 F X) := by
    have hd : ContDiff ℝ 9 (F X) := ((h₁.2.2 X).sub (h₂.2.2 X)).fixed.smooth 0
    exact (hd.add (contDiff_const.mul (hd.comp contDiff_id.neg))).div_const _
  have eq : ((symPart A) (x-y)).val = relabelRemainder P.L 0 1 (part A 1 F) := by
    funext X φ
    rw [even_eval]
    change ((x.val - y.val) X φ + (x.val - y.val) X (-φ))/2 = _
    rw [hx,hy]
    simp only [step,relabelRemainder,F,Pi.sub_apply,part,map_neg,one_mul]
    split <;> simp
  have hb : large A 0 0 P.κ ((symPart A) (x-y)).val ≤
      ENNReal.ofReal (H * (mass j)^2) * large A 0 0 P.κ w.val := by
    unfold large
    rw [eq,relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hr]
    exact (hp 1 (Or.inl rfl) (hw ▸ even_parity w)).1
  rw [size_val,size_val,← ENNReal.ofReal_mul (by positivity),← mul_assoc] at hb
  exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (by positivity) (normH_nonneg w)) (base_pos P).le)).mp hb) (base_pos P)

end
end ConformalPhi4.Limit
