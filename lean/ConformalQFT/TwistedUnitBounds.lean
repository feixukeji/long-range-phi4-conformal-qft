import ConformalQFT.TwistedUnit
import ConformalQFT.TwistWrap

/-! The initial shift pays a fixed factor in the mass of the insertion.
On one block only the empty family survives at order zero. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Activities Local At Carries reg along RootBound Supported Adj rep block project
  unitPrice unitCap Pol)
open Cluster Polymer Extraction Ins
open scoped SchwartzMap ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
local instance (priority := high) unitBoundEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _
attribute [local irreducible] System.run meshPotential Mesh.sites Shell.covariance

variable {a L : ℕ} [NeZero a] {h κ b c : ℝ} {U : Activities a} {w : Pol a ℝ}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {ha : Odd a}

lemma shifted (hu : JetMass L h κ U b) (hk : 0 ≤ κ)
    {ψ : Sm} (hp : twistedField a ψ) (hc : ∀ X : Finset (Volume.Site a), reg (2*κ) X ψ ≤ c) :
    JetMass L h (2*κ) (fun X φ => U X (φ+ψ)) (c*b) := by
  obtain ⟨w,hw,he,hj⟩ := hu
  have hcp : 0 ≤ c := (Volume.reg_pos _ ∅ _).le.trans (hc _)
  refine ⟨fun X => c*w X,fun X => mul_nonneg hcp (hw X),?_,?_⟩
  · simpa only [mul_sum,mul_left_comm c] using mul_le_mul_of_nonneg_left he hcp
  intro X φ hφ f hf
  have hx : along (fun ϕ => U X (ϕ+ψ)) φ f = along (U X) (φ+ψ) f :=
    funext fun t => congrArg _ (add_right_comm ..)
  rw [hx]
  obtain ⟨hd,ht⟩ := hj X _ (add_twisted hφ hp) f hf
  refine ⟨hd,ht.trans ((mul_le_mul_of_nonneg_left ((Volume.reg_add hk _ _ _).trans
    (mul_le_mul_of_nonneg_left (hc _) (Volume.reg_pos ..).le)) (hw X)).trans_eq ?_)⟩
  ring

lemma unit_mass (hv : Single h (fun i φ => weights S g m k a φ i)) (hk : 0 ≤ κ)
    (hw : RootBound ((S.L:ℝ)^5) w b) (hb : 0 ≤ b)
    (hu : ∀ Y, NineBound h κ Y (torus hs S g m k ha Y) (w Y)) (B : Finset Blk) :
    JetMass S.L h κ (seed hs S g m k ha B 0) (unitPrice ((S.L:ℝ)^5) b B.card) := by
  have hL : 1 ≤ (S.L:ℝ)^5 := one_le_pow₀ (by exact_mod_cast S.odd.pos)
  refine ⟨unitCap w (project a B),Volume.unitCap_nonneg hw.nonneg _,?_,fun X => ?_⟩
  · have hc : (project a B).card ≤ B.card := by
      unfold project
      convert! (card_image_le (s := B) (f := fun y => Volume.reduce a y.pos)) using 1
      congr!
    exact (Volume.unit_total hL hw hb _ _).trans (Volume.price_mono hL hb hc)
  have he : seed hs S g m k ha B 0 X = fun φ => unitA Adj X (weights S g m k a φ)
      (End.evalA (torus hs S g m k ha) φ) (project a B) X := by
    funext φ; rw [seed,add_zero]
  rw [he]
  exact unit_jet hv hk hw.nonneg hu _ _

lemma seed_mass (hv : Single h (fun i φ => weights S g m k a φ i)) (hk : 0 ≤ κ)
    (hw : RootBound ((S.L:ℝ)^5) w b) (hb : 0 ≤ b)
    (hu : ∀ Y, NineBound h κ Y (torus hs S g m k ha Y) (w Y)) (B : Finset Blk)
    {ψ : Sm} (hp : twistedField a ψ) (hc : ∀ X : Finset (Volume.Site a), reg (2*κ) X ψ ≤ c) :
    JetMass S.L h (2*κ) (seed hs S g m k ha B ψ) (c*unitPrice ((S.L:ℝ)^5) b B.card) := by
  have hi := shifted (unit_mass hs hv hk hw hb hu B) hk hp hc
  have he : (fun X φ => seed hs S g m k ha B 0 X (φ+ψ)) = seed hs S g m k ha B ψ := by
    funext X φ; rw [seed,seed,add_zero]
  rwa [he] at hi

def singleUnit (S : System) (g m : ℝ) (k a : ℕ) [NeZero a] : Activities a :=
  fun X φ => if X = {0} then weights S g m k a φ 0 else 0

lemma unit_saving (hv : Single h (fun i φ => weights S g m k a φ i)) (hk : 0 ≤ κ)
    (hw : RootBound ((S.L:ℝ)^5) w b) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : ∀ Y, NineBound h κ Y (torus hs S g m k ha Y) (w Y)) :
    JetMass S.L h κ (seed hs S g m k ha center 0 - singleUnit S g m k a)
      (b * unitPrice ((S.L:ℝ)^5) 1 1) := by
  have hL : 1 ≤ (S.L:ℝ)^5 := one_le_pow₀ (by exact_mod_cast S.odd.pos)
  have ht : RootBound ((S.L:ℝ)^5) (fun X => w X/b) 1 := by
    refine ⟨fun Y => div_nonneg (hw.nonneg Y) hb.1.le,fun i => ?_⟩
    simp only [Volume.rootSum,← mul_div_assoc,← Finset.sum_div]
    exact div_le_one_of_le₀ (hw.bound i) hb.1.le
  have hz : project a center = {0} := by
    simp only [center,project,image_singleton]
    congr 1
    funext i
    exact Int.cast_zero
  refine ⟨fun X => b * unitCap (fun Y => w Y/b) {0} X,fun X =>
    mul_nonneg hb.1.le (Volume.unitCap_nonneg ht.nonneg _ _),?_,fun X => ?_⟩
  · have hh := Volume.unit_total hL ht zero_le_one {0} univ
    rw [card_singleton] at hh
    simpa only [mul_sum,mul_left_comm b] using mul_le_mul_of_nonneg_left hh hb.1.le
  have he := unit_change hv hk hw.nonneg hu hb {0} X
  simpa only [seed,Pi.sub_apply,Pi.sub_def,add_zero,hz,prod_singleton,singleUnit] using! he

lemma seed_zero_cost {B : Finset Blk} (hB : ∀ x ∈ B, x.lev = 0)
    (hκ : 0 ≤ κ) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a] (H : Sm) (hh : Volume.Confined B H),
    Outside a B (signedWrap a hh.compact) ∧ ∀ X : Finset (Volume.Site a),
      reg (2*κ) X (signedWrap a hh.compact) ≤ largeReg (2*κ) (restrictSmooth 6 (by decide) B H) := by
  filter_upwards [signedWrap_local hB ∅] with a ha _ H hh
  exact ⟨fun _ hd => signedWrap_off hh hd,(ha H hh).2.2 _ (by positivity)⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
