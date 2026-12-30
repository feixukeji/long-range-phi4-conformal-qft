import ConformalPhi4.Limit.PeriodSum

/-! 无穷格上逐坐标识别。体气体是偶函数，所以一阶洞导数及二阶交叉项均为零。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {k : Data A} {n : ℕ}

lemma box_even (hc : A.Critical g μ) (n r : ℕ) (X : Finset Blk) (φ : Sm) :
    boxRatio A g μ n X r (-φ) = boxRatio A g μ n X r φ := by
  have hk (Y) (ψ) : A.bulkInput g μ n Y (-ψ) = A.bulkInput g μ n Y ψ :=
    stepInputK_neg (hc.adm n).support (hc.adm n).symmetry _ _ _
  have hv (Y) (ψ) : potentialAt A g μ n Y (-ψ) = potentialAt A g μ n Y ψ :=
    potential_neg MeasurableSet.univ _ _ _ _
  simp only [boxRatio,map_neg,hk,hv]

lemma even_deriv_zero {F : ℝ → ℂ} (h : ∀ t, F (-t) = F t) : deriv F 0 = 0 := by
  have he := deriv_comp_neg F 0
  rw [funext h,neg_zero] at he
  linear_combination he / 2

lemma zero_hole_jet (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (z : E3) (hx : Level X) :
    let u := rootDir D (euclid z)
    jetLimit A g μ n u X 0 = hole A g μ n X ∧ jetLimit A g μ n u X 1 = 0 ∧
      jetLimit A g μ n u X 2 = holeSecond A g μ n z X := by
  intro u
  have hu := dir_range (root_direction D (euclid z))
  have h := tendsto_pi_nhds.mp (box_jet_limit room hc n hx hu)
  have ht : Tendsto (fun q => boxRatio A g μ n X q ((0:ℝ) • u)) atTop
      (𝓝 (jetLimit A g μ n u X 0)) := h 0
  simp only [zero_smul] at ht
  refine ⟨tendsto_nhds_unique ht ((terminal_interface room hc n).limit _ hx),?_,?_⟩
  · have hzero (r : ℕ) : deriv (fun t : ℝ => boxRatio A g μ n X r (t • u)) 0 = 0 := by
      refine even_deriv_zero fun t => ?_
      have heq : (-t) • u = -(t • u) := by ext; exact neg_mul t _
      exact (congrArg (boxRatio A g μ n X r) heq).trans (box_even hc _ _ _ _)
    exact tendsto_nhds_unique (h 1) (tendsto_const_nhds.congr fun q => (hzero q).symm)
  have h₂ : Tendsto (fun q => d₂ (boxRatio A g μ n X q) u u) atTop
      (𝓝 (jetLimit A g μ n u X 2)) := (h 2).congr fun q => (diag_second _ u).symm
  exact h₂.limUnder_eq.symm

lemma markLine_zero (A : D.Dynamics P ε) (k : Data A) (X : Finset Blk) (u : Sm) :
    component 0 (markLine A k X u) = k X 0 := by
  change markLine _ _ _ _ 0 = _
  rw [markLine,zero_smul,evalData,map_zero]

lemma markLine_jet (hk : Regular (k X)) (z : E3) {j : Fin 3} (hj : j ≠ 0) :
    component j (markLine A k X (rootDir D (euclid z))) = rootActivity A k z j.val X := by
  let f := restrictSmooth A.S.rg.σ A.S.rg.hσ X (rootDir D (euclid z))
  have hu : ContDiff ℝ 9 (k X) := by obtain ⟨U,hU⟩ := hk; rw [← hU]; exact U.smooth
  have hv := iteratedDeriv_affine hu 0 f (j := j.val) (by omega)
  have he : (fun t : ℝ => k X (0 + t • f)) = markLine A k X (rootDir D (euclid z)) := by
    funext t; rw [zero_add,markLine,evalData,map_smul]
  rw [he] at hv
  refine Eq.trans ?_ hv
  fin_cases j
  · exact (hj rfl).elim
  · simp [component]
  · simp [component,iteratedDeriv_succ]

lemma last_as_term (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (z : E3)
    (hw : AtMark A 0 B k) (ho : origin 0 ∈ B) {j : Fin 3} (hj : j ≠ 0) (X : Finset Blk) :
    lastTerm A g μ n k (rootDir D (euclid z)) j X = rootReadTerm A g μ n j.val z k X := by
  rw [lastTerm,rootReadTerm]
  by_cases hx : IsPoly P.L 0 X ∧ origin 0 ∈ X
  · rw [if_pos hx,if_pos (show Level X from hx.1.2)]
    obtain ⟨h0,h1,h2⟩ := zero_hole_jet room hc n z hx.1.2
    have h := markLine_jet (A := A) (hw.2.2 X) z hj
    fin_cases j
    · exact (hj rfl).elim
    · change component 1 _ * jetLimit _ _ _ _ _ _ 0 + component 0 _ * jetLimit _ _ _ _ _ _ 1 = _
      rw [h1,h0,mul_zero,← h]; rfl
    · change component 2 _ * jetLimit _ _ _ _ _ _ 0 + 2*(component 1 _ * jetLimit _ _ _ _ _ _ 1) +
        component 0 _ * jetLimit _ _ _ _ _ _ 2 = _
      rw [h0,h1,h2,mul_zero,mul_zero,add_zero,markLine_zero,← h]; rfl
  rw [if_neg hx]
  split
  swap
  · rfl
  have hn : k X = fun _ => 0 := by
    by_cases h : IsPoly P.L 0 X
    · exact funext (hw.2.1 _ fun h' => hx ⟨h,h' ho⟩)
    exact funext (hw.1 X h)
  have he : markLine A k X (rootDir D (euclid z)) = fun _ => 0 := by
    funext t; rw [markLine,evalData,hn]
  rw [he]; fin_cases j <;> simp [jetTimes,component_zero]

lemma last_as_read (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (z : E3)
    (hw : AtMark A 0 B k) (ho : origin 0 ∈ B) {j : Fin 3} (hj : j ≠ 0) :
    (lastRead A g μ n k (rootDir D (euclid z)) j).re = rootRead A g μ n j.val z k := by
  rw [lastRead,rootRead,funext (last_as_term room hc n z hw ho hj)]

end
end ConformalPhi4.Limit
