import ConformalQFT.TwistObserveSource

/-! The Laplace transform divided by its real Gaussian prefactor is a
readout of the translated mark. The translation is tested on every site
of the original box, up to its outermost face. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Observe
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
  SpinCompact Ordinary
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  Volume.lifted march meshRun gas dressed remainderLaw signedLaw quadraticShift

private lemma half_box {a H : ℕ} (hH : 0 < H) (z : Box (a*H)) (i : Fin 3) :
    |point H z.val i| ≤ (a:ℝ)/2 := by
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp z.property i)
  have h₀ : |z.val i| ≤ ((a*H/2:ℕ):ℤ) := abs_le.mpr h
  have h₁ : 2 * |z.val i| ≤ ((a*H:ℕ):ℤ) := by omega
  have h₂ : 2 * |(z.val i:ℝ)| ≤ (a:ℝ)*H := by exact_mod_cast h₁
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  change |(H:ℝ)⁻¹ * (z.val i:ℝ)| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  linarith

private lemma law_side {q L : ℕ} (hq : Odd q) (ho : Odd L) (k l : ℕ) (s g m : ℝ) :
    signedLaw s g m (side_odd hq ho (k+l)) =
    signedLaw s g m ((side_odd hq ho l).mul (ho.pow (n := k))) := by
  have h : side q L (k+l) = side q L l * L^k := by
    rw [side_eq,side_eq,Nat.add_comm k l,pow_add,mul_assoc]
  exact (show ∀ {a b : ℕ}, a = b → ∀ (ha : Odd a) (hb : Odd b),
    signedLaw s g m ha = signedLaw s g m hb from by
      rintro a b rfl _ _; rfl) h _ _

def laplace {q L : ℕ} (hq : Odd q) (ho : Odd L) (ε g m : ℝ)
    (k l : ℕ) (f : Test) :=
  ∫ σ, Real.exp (sampled (dim ε) ((L:ℝ)^k) f σ)
    ∂signedLaw (power ε) g m (side_odd hq ho (k+l))

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g m : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5))
    {q L : ℕ} [NeZero q] (hq : Odd q) (hq' : 29 ≤ q) (ho : Odd L) (hl : 1 < L)
    (hg : 0 < g)

include hc hB hF hq' hl hg in
theorem moving_readout {k l : ℕ → ℕ} (ht : Tendsto k atTop atTop)
    (ht' : Tendsto l atTop atTop) {f : ℕ → Test} {A : Set R3}
    (hA : IsCompact A) (hA' : ∀ n, tsupport (f n) ⊆ A)
    {D : Finset Blk} (hd : Volume.Level D) {H : ℕ → Sm}
    (hH : ∀ n, Volume.Confined D (H n))
    (hv : ∀ n x, DCutoff.eval (H n) x = shift F (power ε) L (k n) (f n) x) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    Comparison hs S hq g m →
    ∀ᶠ n in atTop, Readout hs S hq g m (k n) (pairing (L^(k n)) (f n)) (hH n) (l n)
      (laplace hq ho ε g m (k n) (l n) (f n) /
        Real.exp (quadraticShift F (power ε) L (k n) (f n) / 2)) := by
  intro S inst hcmp
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have ha : Tendsto (fun n => side q L (l n)) atTop atTop := (side_top hq.pos hl).comp ht'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),inside_box ha hA hA',
    ha.eventually (signedWrap_local hd D)] with n hk hf hw
  have hb : 29 ≤ side q L (l n) := hq'.trans (side_big ho _)
  have hcompact : HasCompactSupport (f n) := hA.of_isClosed_subset (isClosed_tsupport _) (hA' n)
  let ψ := wrapped (hH n) (side q L (l n))
  have hp : twistedField (side q L (l n)) ψ := by
    unfold ψ
    rw [wrapped_eq]
    exact signedWrap_twisted _ _
  have hx (i : Box (side q L (l n)*L^(k n))) :
      DCutoff.eval ψ (point (L^(k n)) i.val) =
        shift F (power ε) L (k n) (f n) (point (L^(k n)) i.val) := by
    unfold ψ
    rw [wrapped_eq,← hv]
    exact (hw (H n) (hH n)).1 _ (half_box (pow_pos ho.pos _) i)
  obtain ⟨hi,hj,hz,heq⟩ := observation hs hc hB hF hn (κ := κ) (c := c) he hq ho hl hg m
    (k n) (l n) hk.ne' hb (f n) hcompact hf ψ hp hx (hcmp.1 _ (side_odd hq ho (l n)) hb)
  refine ⟨hi,hj,hz,?_⟩
  rw [Complex.ofReal_div,div_eq_iff (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    mul_comm,laplace,law_side hq ho]
  exact heq

end
end ConformalQFT.Lattice.Mesh.Quotient.Observe
