import ConformalQFT.TwistedUnitChange

/-! Locality of the marked map and splitting off the source in its
principal part. All changes of representatives are restricted to the
twisted fields and their twisted test lines. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Slice RootBound Local parent reg down inNoise)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance meshPotential meshExtract
local instance (priority := high) directEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {h κ d M : ℝ} {U V : Activities a}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {ha : Odd a}
    {W : Activities (a*S.L)} {j : Sm → ℝ} {D : Finset Blk}

lemma congr_mass (hu : JetMass L h κ U d)
    (he : ∀ X φ, twistedField a φ → U X φ = V X φ) : JetMass L h κ V d := by
  obtain ⟨w,hw,ht,hj⟩ := hu
  exact ⟨w,hw,ht,fun X => (show JetBd h κ X (U X) (w X) from hj X).congr (he X)⟩

lemma local_forward {f : Sm → ℂ} (hw : Local W) (hm : Measurable f) :
    Local (forward hs S g m k ha f W) := by
  apply Volume.local_of_parametric
  intro β _ u X hu
  let t := fun w => slice S g m k a (u w)
  let H := fun w => background hs S g m k ha (u w)
  let J := fun w => H w + insertNoise S.L S.ε (u w) f W
  have hv (i) (hi : i ∈ X) : Measurable fun w => (t w).grouped i :=
    Finset.measurable_prod _ fun x hx => base_meas S g m k hu ((mem_filter.mp hx).2.symm ▸ hi)
  have hV : Measurable fun w => ∏ i ∈ X, (t w).vac i := by
    simp only [t,Slice.vac,slice]
    exact measurable_const
  have hU := torus_local S g m k hs (ha.mul S.odd)
  refine Measurable.sub (show Measurable fun w => (t w).output (shell hs S k ha) (J w) X from ?_)
    (output_meas S g m k hu hU)
  refine hV.inv.mul (Volume.extract_meas (T := Adj) univ (Volume.small a) X
    (F := fun w => (t w).factor) (K := fun w => (t w).integrated (shell hs S k ha) (J w)) hv ?_
    (fun _ hi Z => factor_meas S g m k hu hi Z))
  intro Y hy
  refine Volume.integrated_meas (s := t) (K := J) (fun _ hi => base_meas S g m k hu hi)
    (fun _ hi => difference_meas S g m k hu hi) ?_ hy
  intro Z hz
  have hZ := hu.down_add S.odd S.ε hz
  exact (hU.eval hZ).add ((hm.comp measurable_snd).mul (hw.eval hZ))

lemma direct_integrable {φ : Sm} (hp : twistedField a φ)
    (hi : ∀ Y : Finset (Volume.Site (a*S.L)), Integrable
      (fun ζ => reg (3*κ) Y (down S.L S.ε φ + ζ)) (shell hs S k ha))
    (hw : Local W) (hd : 0 ≤ d) (hb : End.size (2*κ) d W)
    {f : Sm → ℂ} (hm : Measurable f) (hf : Integrable (fun ζ => ‖f ζ‖^3) (shell hs S k ha))
    (Y : Finset (Volume.Site (a*S.L))) :
    Integrable (fun ζ => f ζ * W Y (down S.L S.ε φ + ζ)) (shell hs S k ha) := by
  have ht : ∀ᵐ ζ ∂shell hs S k ha, twistedField (↑(a*S.L):ℝ) ζ := by
    rw [Nat.cast_mul]; exact box_twisted ..
  refine ((hf.add (hi Y)).const_mul d).mono'
    (hm.mul (Volume.local_meas (hw.noise S.odd S.ε φ Y))).aestronglyMeasurable ?_
  filter_upwards [ht] with ζ hz
  let ψ := down S.L S.ε φ + ζ
  have he (n : ℕ) : reg κ Y ψ ^ n = reg ((n:ℝ)*κ) Y ψ := Volume.reg_pow ..
  have hc := Volume.cubic_bound (norm_nonneg (f ζ)) (Volume.reg_pos κ Y ψ).le
  rw [he,he,Nat.cast_ofNat,Nat.cast_ofNat] at hc
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hb.2 Y ψ (add_twisted (down_twisted S.odd.pos _ hp) hz))
    (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc hd

lemma direct_split (hj : Atomic D j M)
    (hi : ∀ φ, twistedField a φ → ∀ Y : Finset (Volume.Site (a*S.L)), Integrable
      (fun ζ => reg (3*κ) Y (down S.L S.ε φ + ζ)) (shell hs S k ha))
    (hw : Local W) (hd : 0 ≤ d) (hb : End.size (2*κ) d W) (X : Finset (Volume.Site a))
    (φ : Sm) (hp : twistedField a φ) :
    direct hs S g m k ha (exponent j) W X φ =
      principal hs S g m k ha W X φ + direct hs S g m k ha (error j) W X φ := by
  obtain ⟨hg,hz⟩ := hj.shell_gaussian hs S k ha
  have hh := (source_powers hj hg hz).1
  have ht : Integrable (fun ζ => ‖exponent j ζ‖^3) (shell hs S k ha) := by
    refine (hh.2 3).mono' (hj.exponent_meas.norm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  rw [← direct_one hs S g m k ha,direct,direct,direct,← sum_add_distrib]
  refine sum_congr rfl fun Y _ => ?_
  have h₁ := direct_integrable hs hp (hi φ hp) hw hd hb hj.exponent_meas ht Y
  have h₂ := direct_integrable hs hp (hi φ hp) hw hd hb (f := 1)
    measurable_const (by simp) Y
  simp only [error,Pi.sub_apply,sub_mul]
  erw [integral_sub h₁ h₂,sub_mul,add_sub_cancel]

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
