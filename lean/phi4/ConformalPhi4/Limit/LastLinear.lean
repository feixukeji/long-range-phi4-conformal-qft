import ConformalPhi4.Limit.LastCoordinate

/-! 末端坐标对标记的实线性。二阶坐标不改变偶投影前后的值。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Jet Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk}
  {k v : Data A} {u : Sm} {n : ℕ}

def SmoothLines (A : D.Dynamics P ε) (k : Data A) (u : Sm) :=
  ∀ X, Level X → D2at (markLine A k X u) 0

lemma smooth_lines {w : Volume.Sequence} (room : JetRoom A) (hw : Fits A B w k)
    (hu : CompactPath u) (hr : ∀ b, C2 b u ≤ A.S.rg.t) : SmoothLines A k u := by
  obtain ⟨_,_,hb,_⟩ := hw.limit
  intro X hx
  obtain ⟨q,h₁,h₂,h₃⟩ := ((line_eventually hw hu hx).and (hb.and (wrap_direction hu hr))).exists
  rw [← h₁]
  exact mark_jet room h₂ h₃ _

lemma component_const_mul {F : ℝ → ℂ} (hf : D2at F 0) (a : ℂ) (j : Fin 3) :
    component j (fun t => a * F t) = a * component j F := by
  rw [congrFun (component_mul (d2at_const a 0) hf) j]
  fin_cases j <;> simp [jetTimes,component]

lemma line_sub (hk : SmoothLines A k u) (hv : SmoothLines A v u) (a : ℝ)
    (hx : Level X) (j : Fin 3) :
    component j (markLine A (k - a • v) X u) =
      component j (markLine A k X u) - (a:ℂ) * component j (markLine A v X u) := by
  have e : markLine A (k - a • v) X u =
      fun t => markLine A k X u t - (a:ℂ) * markLine A v X u t := by
    funext t; simp only [markLine,evalData,Pi.sub_apply,Pi.smul_apply,Complex.real_smul]
  rw [e,component_sub (hk X hx) ((d2at_const _ _).mul (hv X hx)),component_const_mul (hv X hx)]

lemma term_sub (hk : SmoothLines A k u) (hv : SmoothLines A v u)
    (g μ : ℝ) (n : ℕ) (a : ℝ) (j : Fin 3) (X : Finset Blk) :
    lastTerm A g μ n (k - a • v) u j X =
      lastTerm A g μ n k u j X - (a:ℂ) * lastTerm A g μ n v u j X := by
  by_cases hx : Level X
  · simp only [lastTerm,if_pos hx,line_sub hk hv a hx]
    fin_cases j <;> simp [jetTimes] <;> ring
  simp [lastTerm,hx]

lemma read_sub_unit (hk : SmoothLines A k u) (hv : SmoothLines A v u)
    {j : Fin 3} (hs : Summable (lastTerm A g μ n k u j))
    (ht : Summable (lastTerm A g μ n v u j)) (he : lastRead A g μ n v u j = 0) (a : ℝ) :
    lastRead A g μ n (k - a • v) u j = lastRead A g μ n k u j := by
  unfold lastRead at *
  simp_rw [term_sub hk hv]
  rw [hs.tsum_sub (ht.mul_left _),tsum_mul_left,he,mul_zero,sub_zero]

lemma line_smooth_regular (h : Regular (k X)) (u : Sm) :
    ContDiff ℝ 9 (markLine A k X u) := by
  have hh : ContDiff ℝ 9 (k X) := by obtain ⟨K,hK⟩ := h; rw [← hK]; exact K.smooth
  have e : markLine A k X u =
      fun t : ℝ => k X (t • restrictSmooth A.S.rg.σ A.S.rg.hσ X u) := by
    funext t; rw [markLine,evalData,map_smul]
  rw [e]; exact hh.comp (contDiff_id.smul contDiff_const)

lemma even_second {F : ℝ → ℂ} (h : ContDiff ℝ 9 F) :
    component 2 (fun t => (F t + F (-t))/2) = component 2 F := by
  have h' : ContDiff ℝ 9 (fun t : ℝ => F (-t)) := h.comp contDiff_id.neg
  have e : deriv (fun t => F (-t)) = -(fun t => deriv F (-t)) :=
    funext fun t => deriv_comp_neg F t
  have e₂ : component 2 (fun t => F (-t)) = component 2 F := by
    change deriv (deriv _) 0 = deriv (deriv F) 0
    rw [e,deriv.neg,deriv_comp_neg,neg_zero,neg_neg]
  have he : (fun t => (F t + F (-t))/2) = fun t => (1/2:ℂ) * (F t + F (-t)) := by
    funext t; ring
  rw [he,component_const_mul ((smooth_two h).add (smooth_two h')),
    component_add (smooth_two h) (smooth_two h'),e₂]
  ring

lemma last_even (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (z : E3)
    (h : ∀ X, Regular (k X)) :
    lastRead A g μ n (part A 1 k) (rootDir D (euclid z)) 2 =
      lastRead A g μ n k (rootDir D (euclid z)) 2 := by
  let v := rootDir D (euclid z)
  refine tsum_congr fun X => ?_
  by_cases hx : Level X
  swap
  · simp [lastTerm,hx]
  have he : markLine A (part A 1 k) X v = fun t => (markLine A k X v t + markLine A k X v (-t))/2 := by
    funext t; simp only [markLine,evalData,part,one_mul,
      show (-t) • v = -(t • v) by ext; exact neg_mul _ _,map_neg]
  have h₂ := even_second (line_smooth_regular (A := A) (h X) v)
  have h1 : jetLimit A g μ n v X 1 = 0 := (zero_hole_jet room hc n z hx).2.1
  change lastTerm _ _ _ _ _ v _ _ = lastTerm _ _ _ _ _ v _ _
  simp only [lastTerm,if_pos hx,jetTimes,Matrix.cons_val_two,h1,mul_zero,add_zero,
    markLine_zero,he,h₂]
  simp [component,markLine,evalData]

end
end ConformalPhi4.Limit
