import ConformalPhi4.UV.Coupling.Close

/-! 同一输入时 g 和 μ 两个抽取读数的误差趋零。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk}

lemma g_close (O : Orbit P ε) : Close (fun k => (O.x k).g) (fun k => (O.x k).g) := by
  apply Close.same (B := O.S.rg.gMax)
  intro k
  rw [O.xg,Complex.norm_real,Real.norm_eq_abs]
  exact (O.S.rg.quartic_size O.S.scales.box (u := O.u k) ((O.crit.box k).trans (by norm_num))).2.2

lemma m_close (O : Orbit P ε) : Close (fun k => (O.x k).m) (fun k => (O.x k).m) := by
  apply Close.same (B := ε)
  intro k
  rw [O.xm,Complex.norm_real,Real.norm_eq_abs]
  exact O.m_bound k

abbrev Args := ℂ × ℂ × ℝ × ℂ × ℂ × ℂ

def evalCoef (L : ℕ) (e : ℝ) (n : ℕ) (z : Args) (i : Fin 6) :=
  remainderCoefficients n z.1 z.2.1 ((L:ℝ)^(-(3-e)/2) * z.2.2.1) z.2.2.2.1
    z.2.2.2.2.1 z.2.2.2.2.2 (fun _ => 0) i

lemma continuous_evalCoef (L : ℕ) (e : ℝ) (n : ℕ) {i : Fin 6} (hi : i = 0 ∨ i = 1) :
    Continuous (fun z => evalCoef L e n z i) := by
  rcases hi with rfl|rfl <;> simp [evalCoef,remainderCoefficients] <;> fun_prop

abbrev coef (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) :=
  stepRCoef P.L ε J.D.cov J.M.P (O.x k)

lemma coef_close (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hx : IsPoly P.L 0 X) {i : Fin 6} (hi : i = 0 ∨ i = 1) :
    Close (fun k => coef O (O.J k) k X i) (fun k => coef O J k X i) := by
  have hz j (hj' : j < 9) := jet_close h hj hg hx hj'
  have ha := (g_close O).pair ((m_close O).pair ((cp_close hj hg).pair
    ((hz 0 (by decide)).pair ((hz 2 (by decide)).pair (hz 4 (by decide))))))
  have ht := ha.map (continuous_evalCoef P.L ε X.card hi)
  rcases hi with rfl|rfl <;> exact ht

abbrev total (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (i : Fin 6) :=
  ∑ X ∈ Flow.sm P.L FSp.Δ₀, coef O J k X i

lemma total_close (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    {i : Fin 6} (hi : i = 0 ∨ i = 1) :
    Close (fun k => total O (O.J k) k i) (fun k => total O J k i) :=
  Close.sum (Flow.sm P.L FSp.Δ₀) (f := fun X k => coef O (O.J k) k X i)
    (g := fun X k => coef O J k X i)
    (fun _ hx => coef_close h hj hg ((mem_sm_iff P.odd.pos).mp hx).1 hi)

lemma eg_formula {s : RG} (J : s.Shell) (x : s.Input) :
    J.eg x = -((s.q:ℂ) * ∑ X ∈ Flow.sm s.L FSp.Δ₀,
      stepRCoef s.L s.ε J.D.cov J.M.P x X 0) := by
  have hq : 3 - 4 * s.d = s.ε := by unfold RG.d scalingDimension; ring
  have ht : -(2 * s.d) = -(3 - s.ε) / 2 := by unfold RG.d scalingDimension; ring
  dsimp only [RG.Shell.eg,RG.Shell.step,concreteStep,nextCouplings,stepRCoef,id,RG.Shell.av]
  rw [hq,ht]
  unfold RG.q
  push_cast
  ring

lemma read_formula (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) :
    J.eg (O.x k) = -((O.S.rg.q:ℂ) * total O J k 0) ∧
    J.em (O.x k) = -((O.S.rg.lam:ℂ) * total O J k 1) -
      6 * (J.D.cov.Cp 0:ℂ) * ((O.S.rg.q:ℂ) * total O J k 0) := by
  let s := O.S.rg
  let x := O.x k
  let c4 := (s.q : ℂ) * total O J k 0
  let c2 := (s.lam : ℂ) * total O J k 1
  refine ⟨eg_formula J x,?_⟩
  have hm := concreteStep_mass_correction (D := J.D) (M := J.M) (hL := s.odd) x J.v
  change (J.step x).m - (s.lam : ℂ) * x.m =
    -(s.q : ℂ) ^ 2 * (J.bv : ℂ) * x.g ^ 2 - c2 - 6 * (J.D.cov.Cp 0 : ℂ) * c4 at hm
  change J.em x = -c2 - 6 * (J.D.cov.Cp 0 : ℂ) * c4
  rw [RG.Shell.em,hm]
  push_cast
  ring

theorem readouts (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Bulk.readouts O J := by
  have h₄ := total_close h hj hg (i := 0) (.inl rfl)
  have h₂ := total_close h hj hg (i := 1) (.inr rfl)
  have ha := h₄.map (f := fun z => (-((O.S.rg.q:ℂ) * z)).re) (by fun_prop)
  have hb := (h₂.pair ((cp_close hj hg).pair h₄)).map (f := fun z =>
    (-((O.S.rg.lam:ℂ) * z.1) - 6 * (z.2.1:ℂ) * ((O.S.rg.q:ℂ) * z.2.2)).re) (by fun_prop)
  have ha' := ha.diff
  have hb' := hb.diff
  unfold Bulk.readouts
  simp_rw [fun J k => (read_formula O J k).1,fun J k => (read_formula O J k).2]
  constructor
  · refine ha'.congr (fun k => ?_)
    rfl
  · refine hb'.congr (fun k => ?_)
    dsimp only

end
end ConformalPhi4.Flow.FC.UV.Coupling
