import ConformalPhi4.Volume.LimitBox

/-! Mixed derivatives from diagonal derivatives in the plane spanned by two test fields. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}
def PlaneSmooth (F : Sm → ℂ) :=
  ∀ u v : Sm, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F (p.1 • u + p.2 • v)) 0

lemma plainOut_smooth (hc : A.Critical g m) (n r : ℕ) (X : Finset Blk) :
    PlaneSmooth (plainOut A g m n r X) := by
  intro u v
  have hs (Y) : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      restrictSmooth A.S.rg.σ A.S.rg.hσ Y (p.1 • u + p.2 • v)) := by
    simp only [map_add,map_smul]
    fun_prop
  refine ContDiffAt.sum fun C _ => ContDiffAt.mul (contDiffAt_prod fun i _ => ?_)
    (contDiffAt_prod fun Y _ => ?_)
  · have ht := A.trace_bound (X := {i}) (i := i.lev) (by simp)
    exact (((ht.potential_smooth MeasurableSet.univ _ _ _).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 9)
      |>.comp (hs _)).neg.cexp).contDiffAt
  obtain ⟨K,hK⟩ := regular_bulk hc n Y
  dsimp only [evalData]
  rw [← hK]
  exact ((K.smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 9)).comp (hs _)).contDiffAt

theorem box_smooth (room : TerminalRoom A) (hc : A.Critical g m) (n r : ℕ) (X : Finset Blk) :
    PlaneSmooth (Limit.boxRatio A g m n X r) := by
  intro u v
  have h := plainOut_smooth hc n r X u v
  have h' := plainOut_smooth hc n r ∅ u v
  have hn : plainOut A g m n r ∅ 0 ≠ 0 := by
    rw [out_zero hc]
    exact Complex.ofReal_ne_zero.mpr
      (((endGas_plain room hc n (window_lev r)).formula (empty_subset _)).1.ne')
  simp only [Limit.boxRatio,div_eq_mul_inv]
  exact h.mul (h'.inv (by simpa using hn))

set_option maxHeartbeats 700000 in
lemma plane_second {G : ℝ × ℝ → ℂ} (h : ContDiffAt ℝ 2 G 0) (u v : ℝ × ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => G (t • u + s • v)) 0) 0 =
      fderiv ℝ (fderiv ℝ G) 0 u v := by
  have hs (z : ℝ × ℝ) (x : ℝ) : HasDerivAt (fun t : ℝ => t • z) z x := by
    simpa using (hasDerivAt_id' x).smul_const z
  have he : (fun t : ℝ => deriv (fun s : ℝ => G (t • u + s • v)) 0) =ᶠ[𝓝 0]
      fun t : ℝ => fderiv ℝ G (t • u) v := by
    have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
      simpa using (hs u 0).continuousAt.tendsto
    filter_upwards [ht.eventually (h.eventually (by simp))] with t h'
    have hd := (h'.differentiableAt (by norm_num)).hasFDerivAt
    have hf : HasFDerivAt G (fderiv ℝ G (t • u)) (t • u + (0:ℝ) • v) := by simpa
    exact (hf.comp_hasDerivAt 0 ((hs v 0).const_add (t • u))).deriv
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hf : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0) ((0:ℝ) • u) := by simpa
  rw [he.deriv_eq]
  simpa using ((hf.comp_hasDerivAt 0 (hs u 0)).clm_apply (hasDerivAt_const (0:ℝ) v)).deriv

lemma plane_diag {G : ℝ × ℝ → ℂ} (h : ContDiffAt ℝ 2 G 0) (u : ℝ × ℝ) :
    deriv (deriv (fun t : ℝ => G (t • u))) 0 = fderiv ℝ (fderiv ℝ G) 0 u u := by
  have hh (t : ℝ) : deriv (fun s : ℝ => G (t • u + s • u)) 0 =
      deriv (fun s : ℝ => G (s • u)) t := by
    simp_rw [← add_smul]
    simpa using deriv_comp_const_add (fun s : ℝ => G (s • u)) t 0
  simpa only [hh] using plane_second h u u

def lineSecond (F : Sm → ℂ) (u : Sm) := deriv (deriv (fun t : ℝ => F (t • u))) 0

theorem polar {F : Sm → ℂ} (h : PlaneSmooth F) (u v : Sm) :
    Limit.d₂ F u v = (lineSecond F (u+v) - lineSecond F u - lineSecond F v)/2 := by
  let G := fun p : ℝ × ℝ => F (p.1 • u + p.2 • v)
  let a : ℝ × ℝ := (1,0)
  let b : ℝ × ℝ := (0,1)
  have hg : ContDiffAt ℝ 2 G 0 := h u v
  have he := plane_second hg a b
  have ha := plane_diag hg a
  have hb := plane_diag hg b
  have hc := plane_diag hg (a+b)
  rw [map_add,map_add,_root_.add_apply,_root_.add_apply,
    (hg.isSymmSndFDerivAt (by simp)).eq b a] at hc
  simp only [G,a,b,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    zero_add,add_zero,mul_one,mul_zero,zero_smul,← smul_add] at he ha hb hc
  unfold Limit.d₂ lineSecond
  rw [he,ha,hb,hc]
  ring

end
end ConformalPhi4.Volume
