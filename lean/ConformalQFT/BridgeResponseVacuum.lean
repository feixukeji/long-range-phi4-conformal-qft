import ConformalQFT.BridgeMark

/-! Smallness of the vacuum normalization and of the change from the
uncovered weight to the new single-site unit. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Volume (Activities Slice JetBd Disk diskRate diskRadius shiftBlock reg along rep upper)
open Mesh.Quotient.Marks (rate_pos product_delta)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
attribute [local instance high] siteEq

variable {a : ℕ} [NeZero a] {h κ R δ : ℝ}
    {v : Sm → Volume.Site a → ℂ} {F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ}

lemma replace_one (hd : Disk h κ R v F) (hR : 1 < R) (i : Volume.Site a) :
    JetBd h κ {i} (fun φ => shiftBlock a v F (fun _ => 1) φ i - Complex.exp (v φ i)) (diskRate R) := by
  intro φ hp f hf
  let u := fun t : ℝ => v (φ+t • f) i
  let s := fun (_ : Unit) (t : ℝ) =>
    ∑ W ∈ (Volume.small a).filter (fun W => i ∈ W), F (φ+t • f) W i
  have hu : ContDiff ℝ 9 u := hd.base φ hp f hf.1 i
  have hs (_ : Unit) : ContDiff ℝ 9 (s ()) := ContDiff.sum fun W _ => hd.shift φ hp f hf.1 W i
  have hz (z : Unit → ℂ) (hz : ∀ w ∈ ({()} : Finset Unit), ‖z w‖ ≤ 2*R) :
      Jn 9 (fun t => Complex.exp (Jet.lin {()} u s z t)) 0 ≤ 4 * reg κ {i} φ := by
    have hb := (hd.stable (fun _ => z ()) (fun _ _ => hz () (mem_singleton_self _)) i φ hp f hf).2
    simpa only [Jet.lin,sum_singleton,shiftBlock,u,s,mul_sum] using! hb
  have he (z : Unit → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) (k : Unit) (_ : k ∈ ({()} : Finset Unit)) :
      ‖Jet.par {()} (fun _ : Unit => 0) (fun _ _ => 1) z k‖ ≤ 2*R := by
    simp only [Jet.par,sum_singleton,mul_one,zero_add]
    linarith [hz ()]
  have ht := Jn_alt_exp hu (K := ({()} : Finset Unit)) (s := s) (fun _ _ => hs ())
    {()} (fun _ => 0) (fun _ _ => 1) hR hz he
  have ht' : Jn 9 (fun t => Complex.exp (u t) * (Complex.exp (s () t)-1)) 0 ≤
      10 * (4 * reg κ {i} φ) * (2/R) := by
    simpa only [Jet.lin,sum_singleton,prod_singleton,zero_mul,add_zero,one_mul,
      card_singleton,pow_one,show ((9:ℕ):ℝ)+1 = 10 by norm_num] using ht
  have heq : along (fun φ => shiftBlock a v F (fun _ => 1) φ i - Complex.exp (v φ i)) φ f =
      fun t => Complex.exp (u t) * (Complex.exp (s () t)-1) := by
    funext t
    simp only [along,shiftBlock,u,s,one_mul,Complex.exp_add,mul_sub,mul_one]
  rw [heq]
  refine ⟨hu.cexp.mul ((hs ()).cexp.sub contDiff_const),ht'.trans ?_⟩
  have h₁ := Volume.rate_bound hR (n := 1) (m := 1) le_rfl (by decide)
  rw [pow_one,pow_one,pow_one] at h₁
  exact le_trans (le_of_eq (by ring : 10 * (4 * reg κ {i} φ) * (2/R) =
    10 * 4 * (2/R) * reg κ {i} φ)) (mul_le_mul_of_nonneg_right h₁ (Volume.reg_pos ..).le)

lemma return_unit (hd : Disk h κ R v F) (hR : 1 < R)
    (hr : diskRate R ≤ δ) (i : Volume.Site a) {z : ℂ} (hz : ‖z‖ ≤ 2) (hz' : ‖z-1‖ ≤ δ*2) :
    JetBd h κ {i} (fun φ => z * shiftBlock a v F (fun _ => 1) φ i -
      Complex.exp (v φ i)) (10*δ) := by
  have he : JetBd h κ {i} (fun φ => Complex.exp (v φ i)) 4 := by
    refine (hd.stable (fun _ => 0) (fun _ _ => by rw [norm_zero]; linarith) i).congr ?_
    intro φ _; simp [shiftBlock]
  refine ((((replace_one hd hR i).smul z).add (he.smul (z-1))).mono (c := 10*δ) ?_).congr ?_
  · linarith [mul_le_mul hz hr (rate_pos hR) zero_le_two]
  intro φ _; ring

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) (ha : 29 ≤ a)
  (hy : A.S.rg.Adm (A.S.rg.input y)) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
  (hz : P.CL * (D.center P.L ε)^2 ≤ δ/2)

def vacuum (X : Finset (Volume.Site a)) := (∏ i ∈ X, (portion A J y a 0).vac i)⁻¹

include ha hy hδ hz in
lemma vacuum_cost (X : Finset (Volume.Site a)) :
    ‖vacuum A J y X‖ ≤ 2^X.card ∧ ‖vacuum A J y X-1‖ ≤ δ*2^X.card := by
  let v := fun i => ((portion A J y a 0).vac i)⁻¹
  have hv (i) : ‖v i-1‖ ≤ δ := by
    have hv := (portion A J y a 0).blockE_eq (f := rep) Volume.reduce_rep P.odd ha i
    have he := vacuum_lift A J y ha hy 0 (l := upper rep i) rfl
    rw [he] at hv
    unfold v
    rw [← hv,← Complex.exp_neg]
    have hh : ‖(layer A J y).E (upper rep i)‖ ≤ δ/2 :=
      ((J.H.stepCoefficients (1/64) _ (by norm_num) (by norm_num) hy).2.2.2
        (upper rep i) rfl).trans hz
    refine (Complex.norm_exp_sub_one_le (by rw [norm_neg]; linarith [hδ.2])).trans ?_
    rw [norm_neg]; linarith
  rw [vacuum,← prod_inv_distrib]
  obtain ⟨h₁,h₂⟩ := product_delta hδ X hv
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hδ.1.le)⟩

variable [NeZero P.L]

include ha hy hδ hz in
theorem single_change (hR : 1 < diskRadius A) (hr : diskRate (diskRadius A) ≤ δ)
    (hb : (P.L:ℝ)^5 * (10*δ) ≤ 1/32) :
    Mass A P.κ (singleUnit A (J.flow.f y) (J.D.cov.Cp 0) a - principalUnit A J y a) (1/32) := by
  let i : Volume.Site a := 0
  have hd := disk A J y ha hy
  have hv := vacuum_cost A J y ha hy hδ hz {i}
  simp only [card_singleton,pow_one] at hv
  have he : JetBd A.S.rg.h P.κ {i}
      (fun φ => onSite A (J.flow.f y) (J.D.cov.Cp 0) φ i - (portion A J y a φ).grouped i) (10*δ) := by
    refine (return_unit hd hR hr i hv.1 hv.2).congr ?_
    intro φ hφ
    have h₁ : (portion A J y a φ).vac = (portion A J y a 0).vac := rfl
    rw [← coarse A J y ha hy φ hφ,Slice.coarse,h₁,vacuum,prod_singleton,Extraction.newW,shiftBlock,
      grouped A J y hφ,Complex.exp_add,Complex.exp_sum]
    simp only [one_mul,Slice.factor,counterLog]
    rfl
  have hn : 0 ≤ 10*δ := by have := hδ.1; positivity
  refine ⟨fun X => if X = {i} then 10*δ else 0,fun _ => ite_nonneg hn le_rfl,?_,fun X => ?_⟩
  · simpa [mul_ite] using hb
  by_cases hx : X = {i}
  · subst X
    simp only [ite_true]
    exact he.congr (fun φ _ => by simp [singleUnit,principalUnit,i])
  have heq : (singleUnit A (J.flow.f y) (J.D.cov.Cp 0) a - principalUnit A J y a) X = 0 := by
    funext φ; simp [singleUnit,principalUnit,show X ≠ {0} from hx]
  rw [heq]
  simpa only [if_neg hx] using! JetBd.zero A.S.rg.h P.κ X

end
end ConformalQFT.Lattice.Bridge.Response
