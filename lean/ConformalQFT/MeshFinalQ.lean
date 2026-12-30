import ConformalQFT.MeshChange
import ConformalQFT.MeshCouplingGap

/-! The potential change in the second-order term uses both transported
and newly generated kernels. The bound is uniform in the depth, including
the first mesh with spacing one. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.StepReg
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

def terminal (F : ℝ → ℝ) (s : ℝ) {L : ℕ} (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u : Input σ hσ) : RemainderData σ hσ :=
  let v := meshStep F s ho k P u
  fun _ => Mesh.Q.weighted (L^k*L) L 1 v.g v.m (Shell.covariance F s ((3-2*s)/2) L (k+1)) v.w

lemma output_eq (F : ℝ → ℝ) (s : ℝ) {L : ℕ} (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u : Input σ hσ) :
    (meshStep F s ho k P u).R = Step.path F s ho k P u 1 - terminal F s ho k P u := rfl

lemma add_kernel {M : ℕ} {A J : ℝ} {u v : Kernels} (hu : KernelBound M A u)
    (hv : KernelBound M J v) : KernelBound M (A+J) (u+v) := by
  intro p z
  simp only [Pi.add_apply]
  refine ⟨fun h => by rw [(hu p z).1 h,(hv p z).1 h,add_zero],?_⟩
  have h : 0 ≤ Mesh.radius M z := (by positivity : (0:ℝ) ≤ (M:ℝ)⁻¹).trans (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.rpow_nonneg h _)).trans ?_
  rw [mul_add]
  exact add_le_add (hu p z).2 (hv p z).2

include hB hF hn in
theorem terminal_control (hA : 0 < A) :
    ∃ J ≥ (1:ℝ), ∀ {L : ℕ}, 1 ≤ L → ∀ {ε : ℝ}, ε ∈ Ioc (0:ℝ) (1/5) →
    ∀ k : ℕ, Mesh.CovBound (L^k*L) J (cov F ε L (k+1)) ∧
    ∀ w : Kernels, KernelBound (L^k) A w →
      KernelBound (L^k*L) J (nextKernel F (power ε) L k + transferKernel L (scalingDimension ε) w) := by
  obtain ⟨D,hD,H⟩ := uniform_control hB hF hn
  refine ⟨1+(D+A),by linarith,?_⟩
  intro L hl ε he k
  have hc := (H _ (power_interval he) L hl (k+1)).2.2.1
  have hv := (H _ (power_interval he) L hl k).1
  rw [pow_succ,dimension] at hc
  rw [pow_succ] at hv
  have hde : D ≤ 1+(D+A) := by linarith
  refine ⟨fun z => ⟨(hc z).1.trans hde,(hc z).2.trans
    (mul_le_mul_of_nonneg_right hde (sq_nonneg _))⟩,?_⟩
  intro w hw
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have ht := transfer_control (pow_pos hl k) hl he.1.le hw
  exact kernel_mono (add_kernel hv ht) ((add_le_add le_rfl
    (mul_le_of_le_one_left hA.le (Real.rpow_le_one_of_one_le_of_nonpos hL
      (by norm_num)))).trans (le_add_of_nonneg_left zero_le_one))

include hr hB hF in
theorem terminal_change (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ,
    ∃ c₀ > (0:ℝ), ∀ cmin > (0:ℝ), ∀ L : ℕ, ∀ ho : Odd L, 3 ≤ L →
    ∃ C > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, c ∈ Icc cmin c₀ →
    ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 → d ∈ Ioc 0 d₀ → η ≤ 3/16 →
    ∀ (k : ℕ) (u : Input σ hσ), InBox n L k A κ ε c d η u →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let Q := Step.second F (power ε) L k u
    let T := terminal F (power ε) ho k μ u
    changes n L (activityRadius c d) (referenceRadius L ε) κ d C Q T ∧
      ∀ X, Reg n (T X) := by
  obtain ⟨J,hJ,H⟩ := terminal_control hB hF hn hA
  obtain ⟨κ₀,hκ₀,HG⟩ := coupling_gap (hσ := hσ) hs hr hB hF hn hn' hσ' hu hA
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk κ' hk'
  obtain ⟨c₀,hc₀,HC⟩ := Contour.change_uniform n σ hσ' hJ hk.1
  refine ⟨c₀,hc₀,?_⟩
  intro cmin hmin L ho hl
  obtain ⟨N,hN,d₁,hd₁,hgap⟩ := HG κ hk κ' hk' cmin hmin L ho hl
  obtain ⟨C,hC,d₂,hd₂,hchange⟩ := HC L ho.pos N hN
  refine ⟨C,hC,min d₁ d₂,by positivity,?_⟩
  intro ε d c η hcc he hLe hd hη k u hbox μ Q T
  obtain ⟨hdg,hdc⟩ := le_min_iff.mp hd.2
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hgap hcc.1 he hLe ⟨hd.1,hdg⟩ hη k u hbox
  have hM : Odd (L^k*L) := Odd.mul ho.pow ho
  obtain ⟨hcov,hw⟩ := H ho.pos he k
  let v := meshStep F (power ε) ho k μ u
  have hv : KernelBound (L^k*L) J v.w := by
    simp only [v,meshStep,dimension]
    exact hw u.w hbox.2.1
  have hc := hmin.trans_le hcc.1
  have hh : 0 < activityRadius c d := mul_pos hc (Real.rpow_pos_of_pos hd.1 _)
  have hcap := (BMS.Order.radius_fourth hd.1 c).trans_le (pow_le_pow_left₀ hc.le hcc.2 4)
  obtain ⟨ht,ht'⟩ := BMS.Order.reference_bounds ho.pos ⟨he.1,he.2.trans (by norm_num)⟩
  have hq : Q = fun X => Mesh.Q.weighted (X := X) (L^k*L) L 1
      (scalePower L (scalingDimension ε) 4*u.g) (scalePower L (scalingDimension ε) 2*u.m)
      (cov F ε L (k+1)) v.w := by
    funext X φ
    simp only [Q,Step.second,cov,v,meshStep,dimension]
  have hT : T = fun X => Mesh.Q.weighted (X := X) (L^k*L) L 1 v.g v.m (cov F ε L (k+1)) v.w := by
    unfold T terminal cov
    dsimp only
    rw [dimension]
  rw [hq,hT]
  refine ⟨hchange hM ⟨hd.1,hdc⟩ hh hcap ht ht' _ hcov _ hv _ _ v.g v.m h₁ h₂ h₃ h₄ h₅,?_⟩
  intro X
  have hquad : Reg n (meshQ (hσ := hσ) (X := X) (L^k*L) L 1 v.g (cov F ε L (k+1)) v.w) :=
    Mesh.Q.activity n hM ho.pos 1 (trace_bound_uniform hσ') hJ hv hcov v.g
  exact hquad.mul (Mesh.potential_reg n hM hσ' ∅ v.g v.m _).neg.exp

end
end ConformalQFT.Lattice.Mesh.Contour
