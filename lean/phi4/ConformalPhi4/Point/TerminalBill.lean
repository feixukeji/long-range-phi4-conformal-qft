import ConformalPhi4.Point.ManyGas

/-! 任意阶终端代价去体积。每一项只计标记本身，孔洞比值以外的
权重不含体积因子。有奇标记未合并的项在极限中为零。 -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Point.Labels Dynamics
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {w : Sequence} {y : Blk}
  {ι : Type} [DecidableEq ι] {s : Finset ι}

lemma card_stable (hx : Level X) :
    ∀ᶠ q : ℕ in atTop, (project (q+3) X).card = X.card := by
  obtain ⟨r,hr⟩ := (window_eventually hx).exists
  filter_upwards [eventually_ge_atTop (2*r)] with q hq
  refine le_antisymm (project_card_le _ _) ?_
  have h := chart_section (show 2*r+2 ≤ q+3 by omega) hr
  exact (congrArg card h.symm).trans_le card_image_le

def billLimit (v : A.V y) := ∑' X, EndPoint.weightAt 2 v X

lemma bill_limit {v : A.V y} (hw : BeforeShift A {y} w v.val) :
    Tendsto (fun q => bill (atField (w (q+3)) 0)) atTop (𝓝 (billLimit v)) := by
  obtain ⟨b,x,hb,hv⟩ := hw.fits.limit
  let p := fun q : ℕ => project (q+3)
  let F := fun (q : ℕ) (Y : Finset (Site (q+3))) => ((2^Y.card * ‖w (q+3) Y 0‖ : ℝ):ℂ)
  have h₁ (X) (hx : Level X) : Tendsto (fun q => F q (p q X)) atTop
      (𝓝 ((EndPoint.weightAt 2 v X:ℝ):ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp
      ((hv.limit X hx).norm.const_mul ((2:ℝ)^X.card))).congr' ?_
    filter_upwards [card_stable hx] with q hq
    simp only [F,p,hq,Function.comp_apply]
  have h₂ : ∀ᶠ q in atTop, ∑ Y, 2^Y.card * ‖F q Y‖ ≤ b := by
    filter_upwards [hb,hv.atRoot] with q hq hr
    refine le_trans (sum_le_sum fun Y _ => ?_) (hq.total hr)
    rw [show F q Y = ((2^Y.card * ‖w (q+3) Y 0‖ : ℝ):ℂ) from rfl,
      Complex.norm_real,Real.norm_of_nonneg (by positivity),← mul_assoc,← mul_pow]
    norm_num
  have h := tight_sum Level p (fun _ Y => Y.card) F _ eventually_project_inj h₁
    (fun X hx => by simp [EndPoint.weightAt,hv.valid X hx]) h₂
  have ht := h (fun d => by
    obtain ⟨S,hS,h⟩ := hv.small (hb.mono fun _ hq => hq.2.1) d
    refine ⟨S,hS,h.mono fun q hq Y hy hd => ?_⟩
    have hne : w (q+3) Y 0 ≠ 0 := fun hz => hy (by simp [F,hz])
    obtain ⟨X,hX,hp⟩ := hq Y hne hd
    subst Y
    exact @mem_image_of_mem _ _ (Classical.typeDecidableEq _) _ _ _ hX)
  have hc := (Complex.continuous_re.tendsto _).comp ht.2
  rw [← Complex.ofReal_tsum,Complex.ofReal_re] at hc
  refine hc.congr fun q => ?_
  simp only [Function.comp_apply,F,Complex.re_sum,Complex.ofReal_re,bill,atField]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma bill_le (v : A.V y) (hy : y.lev = 0) : billLimit v ≤ Anchored.starNorm v :=
  (EndPoint.weight_sum hy v zero_le_two ((by norm_num : (2:ℝ) ≤ 8).trans (EndPoint.eight P))).2

lemma bill_nn (v : A.V y) : 0 ≤ billLimit v := tsum_nonneg fun _ => by
  unfold EndPoint.weightAt; positivity

lemma bill_odd (v : A.V y) (h : Parity A (-1) v.val) : billLimit v = 0 := by
  have hz (X) : v.val X 0 = 0 := by
    have e := h X 0
    rw [neg_zero,neg_one_mul] at e
    exact neg_eq_self.mp e.symm
  simp [billLimit,EndPoint.weightAt,hz]

end
end ConformalPhi4.Volume
