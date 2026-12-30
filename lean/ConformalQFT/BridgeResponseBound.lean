import ConformalQFT.BridgeResponseMass

/-! At fixed numerical allowances the B9 and B11 estimates give a
bound uniform in the volume, shell, mark, and source. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Pol Local Supported At parent RootBound JetBd jetCost pCost diskRate
  diskRadius fluctBudget fluctCost smallCost CubeBound Room)
open Mesh.Quotient.Marks (sum_cost totalCost)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Dg Volume.fibreLoss Volume.fluctBudget Volume.fluctCost
  Volume.smallCost RG.Shell.step

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε θ δ : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  (ha : 29 ≤ a) (room : Room A) (hy : A.S.rg.Adm (A.S.rg.input y)) {γ : Measure Sm}
  (law : GoodLaw A J a γ) (hθ : θ ∈ Set.Ioc (0:ℝ) 1) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
  (hsum : 27*(fluctBudget P.L ((P.L:ℝ)^5) 12 θ (2*θ) (2*θ) 1 +
    2*smallCost P.L ((P.L:ℝ)^5) θ) ≤ 1)
  (hq : pCost A ≤ δ*θ) (hv : diskRate (diskRadius A) ≤ δ*θ)
  (hz : P.CL * (D.center P.L ε)^2 ≤ δ/2)
  {K : Activities (a*P.L)} (hk : Uniform A K)
  (hu : RootBound ((P.L:ℝ)^5) (jetCost A.S.rg.h P.κ K) (δ*θ))

include ha room hy law hθ hδ hsum hq hv hz hk hu

theorem bound {W : Activities (a*P.L)} (hl : Local W) (hs : Supported W)
    {i : Volume.Site (a*P.L)} (hi : At i W) {b : ℝ} (hb : 0 < b) (hm : Mass A (2*P.κ) W b)
    ⦃t : ℝ⦄ (ht : 0 ≤ t) {j : Sm → ℂ} (hj : Measurable j)
    {r : Sm → ℝ} (hr : CubeBound γ r) (hj' : ∀ ζ, ‖j ζ‖ ≤ t*r ζ) :
    Mass A P.κ (forward A J y γ K j W - direct A J y γ j W) (δ*(b/θ*t)) ∧
    Mass A P.κ (forward A J y γ K j W) (θ⁻¹*t*b) := by
  obtain ⟨w,hws,hwr,hk',hw⟩ := share hδ.1 hθ.1 hb (Volume.jetCost_supported hk.2.1 _ _)
    hu hk.2.2.2.1 hs hm
  obtain ⟨hZ,hZ',hZi,hf,hf',hforward,hdirect⟩ :=
    normalize A J y K hθ.1 hb hl hs hi hj hj' γ
  have ht' : 0 ≤ b/θ*t := by have := hθ.1; positivity
  have hb₁ := b9 A J y hy room.small law hδ hθ.1.le hq hwr.nonneg hk.1 hk'
    hZ hZ' hZi hw ht' hr hf hf'
  have hnw (X) : 0 ≤ fluctCost a P.L 12 θ w X := by
    unfold fluctCost
    refine ActBound.nact_nonneg ?_ X
    rintro (Y|z)
    · exact mul_nonneg (by positivity) (hwr.nonneg Y)
    exact mul_nonneg (by norm_num) hθ.1.le
  have hb₂ := b11 A J y γ K _ _ ha hy hδ ht' hθ.1.le room.disk hv hz hZi hnw hb₁
  rw [hforward,hdirect] at hb₂
  have htot := sum_cost ha P.odd (by exact_mod_cast P.large) hθ.1 hsum hws hwr
  have h₁ := forward_at A J y γ K hi j
  have h₂ := direct_at A J y γ hi j
  have h₃ : At (parent a P.L i) (forward A J y γ K j W - direct A J y γ j W) :=
    fun X hx => by rw [Pi.sub_apply,h₁ X hx,h₂ X hx,sub_zero]
  exact ⟨anchored htot (mul_nonneg hδ.1.le ht') h₃ (fun X => (hb₂ X).1) le_rfl,
    anchored htot ht' h₁ (fun X => (hb₂ X).2) (le_of_eq (by ring))⟩

theorem fixed (hd : δ/θ ≤ 1/16) (hb : (P.L:ℝ)^5 * (10*δ) ≤ 1/32) :
    Response A J y γ K θ⁻¹ := by
  refine ⟨single_change A J y ha hy hδ hz room.disk
    (hv.trans (mul_le_of_le_one_right hδ.1.le hθ.2)) hb,?_⟩
  intro W hl hs i hi b hb' hm
  have H := bound A J y ha room hy law hθ hδ hsum hq hv hz hk hu hl hs hi hb' hm
  constructor
  · have := law.1.1
    have h₁ : CubeBound γ (fun _ => 1) :=
      ⟨fun _ => le_rfl,integrable_const _,by simp⟩
    have he := (H zero_le_one (j := 1) measurable_const h₁ (fun _ => by simp)).1
    rw [direct_one] at he
    obtain ⟨w,hn,hw,hj⟩ := he
    refine ⟨w,hn,hw.trans ?_,hj⟩
    calc
      _ = δ/θ*b := by ring
      _ ≤ 1/16*b := mul_le_mul_of_nonneg_right hd hb'.le
      _ = _ := by ring
  rintro t ht j hj ⟨r,hr,hj'⟩
  exact (H ht hj hr hj').2

end
end ConformalQFT.Lattice.Bridge.Response
