import ConformalQFT.BridgeStepJets

/-! Integrate the full product on a fibre. The joint regulator controls
both differentiation on the line and the cost at its origin. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open JetN Cluster Polymer Extraction Reblock
open Volume (Activities Local Slice Pol JetBd pCost pCost_pos fibreLoss parent lower rep
  Direction down inNoise children wholeReg jr along)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  (h : A.S.rg.Adm (A.S.rg.input y)) {γ : Measure Sm}
  (law : Periodic J.D.Γ ((a:ℝ)*P.L) γ)
  (hm : Integrals (P := P) (ε := ε) a γ P.κ P.κ')
  {X : Finset (Volume.Site a)} {K : Activities (a*P.L)} {w : Pol (a*P.L) ℝ}

include hm in
lemma reg_integral (X : Finset (Volume.Site a)) (φ : Sm) :
    Integrable (wholeReg A X φ) γ ∧ (∫ ζ, wholeReg A X φ ζ ∂γ) ≤
      2^(children P.L X).card * Volume.reg P.κ X φ := by
  have hb := hm .joint (down P.L ε φ) (children P.L X)
  refine ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact (prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => Volume.G_le (by linarith [P.κp] : 3*P.κ ≤ 6*P.κ) _ _)).trans
      (Volume.reg_scale_six A X φ)

include hm in
lemma reg_line (X : Finset (Volume.Site a)) (φ f : Sm) (s : ℝ) :
    ∃ b : Sm → ℝ, Integrable b γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      wholeReg A X (φ+t • f) ζ ≤ b ζ := by
  let R := restrictSmooth 6 (by decide) ((children P.L X).image (lower P.L rep))
  let x := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let c := largeReg P.κ (x+(s-1) • v) + largeReg P.κ (x+(s+1) • v)
  refine ⟨_,(((reg_integral A hm X (φ+(s-1) • f)).1.add
    (reg_integral A hm X (φ+(s+1) • f)).1).const_mul c),fun ζ t ht => ?_⟩
  simp only [Pi.add_apply,wholeReg,Volume.jr_eq,Volume.down_line,map_add,map_smul]
  exact Volume.joint_line P.κp.le x v (R ζ) (by rwa [Metric.mem_ball,Real.dist_eq] at ht)

include law hm in
theorem jet_average {b : ℝ} (G : Sm → Sm → ℂ) (hg : ∀ ψ, Measurable (G ψ)) (hb : 0 ≤ b)
    (hd : ∀ ψ ∈ DCutoff.periodicSet a, ∀ f, Direction A.S.rg.h X f →
      ∀ ζ ∈ DCutoff.periodicSet (↑(a*P.L):ℝ),
      let g := fun t : ℝ => G (ψ+t • f) ζ
      ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ b * wholeReg A X ψ ζ) :
    JetBd A.S.rg.h P.κ X (fun ψ => ∫ ζ, G ψ ζ ∂γ) (b * 2^(children P.L X).card) := by
  intro φ hp f hf
  let S := DCutoff.periodicSet (↑(a*P.L):ℝ)
  let g := fun ζ (t : ℝ) => S.indicator (G (φ+t • f)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t := (hg _).indicator (DCutoff.measurable_periodicSet _)
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ S
    · simp only [g,Set.indicator_of_mem hz]; exact (hd φ hp f hf ζ hz).1
    simp only [g,Set.indicator_of_notMem hz]; exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ b * wholeReg A X (φ+t • f) ζ := by
    by_cases hz : ζ ∈ S
    · have he := Jn_shift 9 (g ζ) t 0
      rw [add_zero] at he
      rw [← he]
      simp only [g,Set.indicator_of_mem hz,add_smul,← add_assoc]
      exact (hd _ (hf.line hp t) f hf ζ hz).2
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg hb (Volume.jr_pos ..).le
  have hdom (s : ℝ) : ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      Jn 9 (g ζ) t ≤ u ζ := by
    obtain ⟨u,hu,hu'⟩ := reg_line A hm X φ f s
    exact ⟨_,hu.const_mul b,fun ζ t ht => (h₃ ζ t).trans (mul_le_mul_of_nonneg_left (hu' _ _ ht) hb)⟩
  have heq : along (fun ψ => ∫ ζ, G ψ ζ ∂γ) φ f = fun t => ∫ ζ, g ζ t ∂γ := by
    funext t
    refine integral_congr_ae ?_
    filter_upwards [law.2.2.2.2] with ζ hz
    rw [← Nat.cast_mul] at hz
    exact (Set.indicator_of_mem (show ζ ∈ S from hz) _).symm
  rw [heq]
  obtain ⟨hi,he⟩ := reg_integral A hm X φ
  refine ⟨(iter_integral h₁ h₂ hdom).1,(Jn_integral_le h₁ h₂ hdom 0 (hi.const_mul b)
    (fun ζ => by simpa only [zero_smul,add_zero] using h₃ ζ 0)).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hb

def factors (K : Activities (a*P.L))
    (C : Finset (Finset (Volume.Site (a*P.L)) ⊕ Volume.Site (a*P.L))) (φ ζ : Sm) :=
  (∏ Y ∈ C.toLeft, inNoise (L := P.L) ε φ K Y ζ) *
    ∏ x ∈ C.toRight, (portion A J y a φ).p x ζ

lemma factors_meas (hl : Local K)
    (C : Finset (Finset (Volume.Site (a*P.L)) ⊕ Volume.Site (a*P.L))) (φ : Sm) :
    Measurable (factors A J y K C φ) :=
  (Finset.measurable_prod _ fun _ _ => Volume.local_meas (hl.noise P.odd ε φ _)).mul
    (Finset.measurable_prod _ fun _ _ => Volume.local_meas (p_local A J y φ _))

include h in
theorem factors_jet (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (w Y))
    (hn : ∀ Y, 0 ≤ w Y) {C : Finset (Finset (Volume.Site (a*P.L)) ⊕ Volume.Site (a*P.L))}
    (ho : Ok Volume.Adj C) (hc : occ C ⊆ children P.L X)
    (φ : Sm) (hp : φ ∈ DCutoff.periodicSet a) (f : Sm) (hf : Direction A.S.rg.h X f)
    (ζ : Sm) (hz : ζ ∈ DCutoff.periodicSet (↑(a*P.L):ℝ)) :
    let H := fun t : ℝ => factors A J y K C (φ+t • f) ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      ((∏ Y ∈ C.toLeft, w Y) * pCost A ^ C.toRight.card) * wholeReg A X φ ζ := by
  intro H
  let B := fun Y (t : ℝ) => inNoise (L := P.L) ε (φ+t • f) K Y ζ
  let G := fun i (t : ℝ) => (portion A J y a (φ+t • f)).p i ζ
  let ψ := down P.L ε φ
  have hB (Y) (hY : Y ∈ C.toLeft) := Volume.shifted_jet A hp hf hz hk hn
    (Y := Y) (fun _ hi => hc (mem_union_left _ (mem_U.mpr ⟨_,hY,hi⟩)))
  have hG (i) (hi : i ∈ C.toRight) := p_jet A J y h hp hf hz
    (x := i) (Volume.mem_child_chart.mp (hc (mem_union_right _ hi)))
  have h₁ : ∀ Y ∈ C.toLeft, ContDiff ℝ 9 (B Y) := fun _ hY => (hB _ hY).1
  have h₂ : ∀ i ∈ C.toRight, ContDiff ℝ 9 (G i) := fun _ hi => (hG _ hi).1
  have h₃ : Jn 9 (fun t => ∏ Y ∈ C.toLeft, B Y t) 0 ≤
      (∏ Y ∈ C.toLeft, w Y) * jr A (U C.toLeft) ψ ζ := by
    rw [Volume.family_jr A ho.1,← prod_mul_distrib]
    exact (Jn_prod_le _ h₁ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hy => (hB _ hy).2))
  have h₄ : Jn 9 (fun t => ∏ i ∈ C.toRight, G i t) 0 ≤
      pCost A ^ C.toRight.card * jr A C.toRight ψ ζ := by
    rw [jr,← prod_const,← prod_mul_distrib]
    exact (Jn_prod_le _ h₂ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hi => (hG _ hi).2))
  have hs := contDiff_prod h₁
  have ht := contDiff_prod h₂
  refine ⟨hs.mul ht,(Jn_mul_le hs ht 0).trans ((mul_le_mul h₃ h₄ (Jn_nonneg ..)
    ((Jn_nonneg ..).trans h₃)).trans ?_)⟩
  rw [mul_mul_mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun _ _ => hn _)
    (pow_nonneg (pCost_pos A).le _))
  have he : jr A (occ C) ψ ζ = jr A (U C.toLeft) ψ ζ * jr A C.toRight ψ ζ := by
    unfold jr occ
    convert prod_union (f := fun x => Volume.Mode.joint.reg 6 P.κ (Volume.alpha A) ψ ζ
      (lower P.L rep x)) ho.2.symm using 1
    congr!
  rw [← he]
  exact Volume.jr_mono A hc ψ ζ

include h law hm in
theorem integrated_jet (he : P.A*ε ≤ 1) {K : Activities (a*P.L)} {w : Pol (a*P.L) ℝ} (hl : Local K)
    (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (w Y)) (hn : ∀ Y, 0 ≤ w Y)
    (X : Finset (Volume.Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (portion A J y a φ).integrated γ
      (inNoise (L := P.L) ε φ K) X) (Volume.fluctCost a P.L (fibreLoss P.L) (pCost A) w X) := by
  unfold Slice.integrated 𝒮 Volume.fluctCost
  let v := fun φ => (portion A J y a φ).v
  let p := fun φ => (portion A J y a φ).p
  let E := fun u : Sm → ℂ => ∫ ζ, u ζ ∂γ
  refine JetBd.act (G := fun φ => wgt (parent a P.L) Volume.Adj univ E (v φ)
    (inNoise (L := P.L) ε φ K) (p φ)) (fun C _ hC _ => if_neg hC) ?_ X
  intro C _ ho _
  let Z := supp (cl (parent a P.L)) C
  have hc : occ C ⊆ children P.L Z := fun _ hx => Volume.mem_child_chart.mpr (mem_supp_cl hx)
  have ha := jet_average A J law hm (factors A J y K C) (factors_meas A J y hl C)
    (mul_nonneg (prod_nonneg fun _ _ => hn _) (pow_nonneg (pCost_pos A).le _))
    (factors_jet A J y h hk hn ho hc)
  refine JetBd.mono ?_ (Volume.cost_cover P.odd C (pCost_pos A).le hn)
  intro φ hp f hf
  let I := units (parent a P.L) univ Z \ occ C
  have hi : ∀ x ∈ I, parent a P.L x ∈ Z := fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2
  obtain ⟨h₁,h₂⟩ := ha φ hp f hf
  obtain ⟨h₃,h₄⟩ := v_product A J y h he hp hf I hi
  simp only [wgt,if_pos ho,E,v,p,Pi.mul_apply,Finset.prod_apply]
  refine ⟨h₁.mul h₃,(Jn_mul_le h₁ h₃ 0).trans ?_⟩
  refine (mul_le_mul h₂ h₄ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₂)).trans_eq ?_
  exact mul_right_comm _ _ _

end
end ConformalQFT.Lattice.Bridge
