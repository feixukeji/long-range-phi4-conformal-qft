import ConformalQFT.TwistedTail
import ConformalPhi4.Volume.Integrands

/-! At the bare scale the polymer gas is just the pointwise Wick tilt.
This identity uses the centered representatives of the finite spin box. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj reduce rep block Z Marked inNoise Activities)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos

variable {a : ℕ} [NeZero a] {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] (g m : ℝ)

def gas (k : ℕ) (ha : Odd a) (φ : Sm) :=
  Z (weights S g m k a φ) (End.evalA (torus hs S g m k ha) φ)

def marked (k : ℕ) (ha : Odd a) (W : Activities a) (φ : Sm) :=
  Marked (weights S g m k a φ) (End.evalA (torus hs S g m k ha) φ) (End.evalA W φ)

lemma gas_fine (k : ℕ) (ha : Odd a) (φ ζ : Sm) :
    gas hs S g m k (ha.mul S.odd) (Volume.down S.L S.ε φ + ζ) =
      Z (slice S g m k a φ).fine
        (inNoise (L := S.L) S.ε φ (torus hs S g m k (ha.mul S.odd))) ζ := by
  rw [Volume.Z_eval]
  simp_rw [fine]
  rfl

omit [NeZero a] in
lemma centered_inj (ha : Odd a) : Function.Injective (fun x : Box a => reduce a x.val) := by
  intro x y h
  have ho := ha.exists_bit1
  obtain ⟨t,ht⟩ := ho
  apply Subtype.ext
  funext i
  have hx := SpinTemper.mem_cube.mp x.property i
  have hy := SpinTemper.mem_cube.mp y.property i
  exact Volume.eq_of_close (a := a) (congrFun h i) (by rw [abs_lt]; omega)

def centered (ha : Odd a) : Box a ≃ Volume.Site a :=
  Equiv.ofBijective (fun x => reduce a x.val) (by
    refine (Fintype.bijective_iff_injective_and_card ..).mpr ⟨centered_inj ha,?_⟩
    have he : 2*(a/2)+1 = a := by obtain ⟨t,ht⟩ := ha.exists_bit1; omega
    simp only [Box,Fintype.card_coe,SpinTemper.card_cube,he,Volume.Site,Fintype.card_fun,
      Fintype.card_fin,ZMod.card])

lemma single_site (x : Blk) : region 1 {x} = {x.pos} := by
  ext z
  rw [region,singleton_biUnion,mem_sites,mem_singleton]
  simp [funext_iff,sub_eq_zero]

omit [NeZero S.L] in
lemma bare_factor (ha : Odd a) (hv : C S 0 0 = variance (power S.ε))
    {φ : Sm} (hp : twistedField a φ) (x : Box a) :
    weights S g m 0 a φ (centered ha x) =
      (Real.exp (-potential (power S.ε) g m ((sample a S.L 0 S.ε φ) x)) : ℂ) := by
  change siteWeight a (depth S 0) _ _ _ φ (Volume.residue a (block 0 x.val)) = _
  rw [weight_eq (H := depth S 0) S.odd.pow hp,blockWeight,depth,pow_zero,
    meshPotential_smoothField (show Odd 1 from odd_one)
      (i := 0) (fun y h => by rw [mem_singleton.mp h]; rfl),single_site,sum_singleton,
    System.run,hv]
  have he : sample a S.L 0 S.ε φ x = DCutoff.eval φ (point 1 x.val) := by
    simp only [sample,pow_zero,Real.one_rpow,one_smul,siteAt_eq]
  rw [he,Complex.ofReal_exp]
  simp only [bare,onsite,potential,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_mul,
    Nat.cast_one,one_pow,div_one]
  rfl

theorem gas_bare (ha : Odd a) (hv : C S 0 0 = variance (power S.ε))
    {φ : Sm} (hp : twistedField a φ) :
    gas hs S g m 0 ha φ =
      (Real.exp (tilt (power S.ε) g m a (sample a S.L 0 S.ε φ).ofLp) : ℂ) := by
  rw [gas,torus,show End.evalA (0 : Activities a) φ = 0 from rfl,Z,Volume.gas_empty_activity,
    ← Equiv.prod_comp (centered ha)]
  simp_rw [bare_factor S g m ha hv hp]
  rw [← Complex.ofReal_prod,← Real.exp_sum,sum_neg_distrib]
  rfl

omit [NeZero S.L] in
lemma initial_variance (hε : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hm : Measurable S.F)
    (hn : (∫ t in Set.Ioi (0:ℝ), t * S.F t ^ 2) = 1) :
    C S 0 0 = variance (power S.ε) := by
  have he := power_interval hε
  rw [C,Shell.covariance_zero ⟨he.1,by linarith [he.2]⟩ hm hn,Shell.full_zero]

end
end ConformalQFT.Lattice.Mesh.Quotient
