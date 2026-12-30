import ConformalQFT.TwistedMarked

/-! Inserting the actual signed shell in the scalar identities. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Z Marked inNoise Activities parent localRing reg Local Slice At HasPowers down)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) integrateEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {φ : Sm} {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g m b d : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ha : Odd a) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 29 ≤ a)
    (hk : κ ∈ Set.Ioc 0 ((mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose / 81))
    (hc : κ ∈ Set.Ioc 0 (potential_update hs hK hr hB hF hn 10 6 (by decide) (by decide) (by decide)).choose)

variable (k : ℕ) (ht : (actual hs hn ho he κ c).Tuned g m) (hp : twistedField a φ)
    (hg : ((actual hs hn ho he κ c).run g m k).g.re ∈ Set.Ioc (0:ℝ) 1)
    (hm : |((actual hs hn ho he κ c).run g m k).m.re| ≤ ((actual hs hn ho he κ c).run g m k).g.re)

include hl hsize hk ht hp hg hm in
theorem gas_admissible (hb : 0 ≤ b) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let U := torus hs S g m k (ha.mul S.odd)
    Local U → End.size κ b U →
    (slice S g m k a φ).Admissible (shell hs S k ha) (background hs S g m k ha φ) := by
  intro S _ U hloc hu
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have hζ : ∀ᵐ ζ ∂shell hs S k ha, twistedField (↑(a*S.L):ℝ) ζ := by
    rw [Nat.cast_mul]; exact box_twisted ..
  have hr' : HasPowers (shell hs S k ha) (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one,fun n => ?_⟩
    simp only [one_pow]; exact integrable_const _
  exact product_int hζ hr' (reg_int hs hr hB hF hn he ha ho hl (by omega) k hk hp)
    (hloc.noise S.odd S.ε φ) (slice_local S g m k φ) hb
    (unweighted_bound S.odd hu hb hk.1.le hp (fun _ => le_rfl)) (p_bounded ht hg hm φ)

include hl hsize hk ht hp hg hm in
theorem mark_admissible (hb : 0 ≤ b) (hd : 0 ≤ d) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let U := torus hs S g m k (ha.mul S.odd)
    Local U → End.size κ b U → ∀ W : Activities (a*S.L), Local W → End.size (2*κ) d W →
    ∀ j : Sm → ℂ, HasPowers (shell hs S k ha) (fun ζ => 1 + ‖j ζ‖) →
    (∀ Y, W Y ≠ 0 → j ∈ localRing S.L (Y.image (parent a S.L))) →
    (slice S g m k a φ).Admissible (shell hs S k ha)
      (background hs S g m k ha φ + insertNoise S.L S.ε φ j W) := by
  intro S _ U hloc hu W hw hw' j hj hj'
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have hζ : ∀ᵐ ζ ∂shell hs S k ha, twistedField (↑(a*S.L):ℝ) ζ := by
    rw [Nat.cast_mul]; exact box_twisted ..
  refine product_int hζ hj (reg_int hs hr hB hF hn he ha ho hl (by omega) k hk hp)
    ?_ (slice_local S g m k φ) (add_nonneg hb hd) ?_ (p_bounded ht hg hm φ)
  · intro Y
    refine Subring.add_mem _ (hloc.noise S.odd S.ε φ Y) ?_
    by_cases hY : W Y = 0
    · have hz : insertNoise S.L S.ε φ j W Y = 0 := by
        funext ζ; simp [insertNoise,inNoise,hY]
      rw [hz]; exact Subring.zero_mem _
    exact Subring.mul_mem _ (hj' Y hY) (hw.noise S.odd S.ε φ Y)
  · intro Y ζ hζ'
    rw [Pi.add_apply,Pi.add_apply,add_mul,add_mul]
    refine (norm_add_le ..).trans (add_le_add
      (unweighted_bound S.odd hu hb hk.1.le hp (r := fun η => 1 + ‖j η‖)
        (fun _ => le_add_of_nonneg_right (norm_nonneg _)) Y ζ hζ') ?_)
    rw [insertNoise,Pi.mul_apply,norm_mul,mul_assoc d,mul_left_comm d]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (hw'.2 Y _ (add_twisted (down_twisted S.odd.pos S.ε hp) hζ')) (norm_nonneg _) (by positivity)

include hl hsize hk hc ht hp hg hm in
theorem integrate_gas (hb : 0 ≤ b) (hh : 0 < ((actual hs hn ho he κ c).stage g k).h) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let U := torus hs S g m k (ha.mul S.odd)
    Local U → End.size κ b U →
    (∫ ζ, gas hs S g m k (ha.mul S.odd) (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * gas hs S g m (k+1) ha φ := by
  intro S _ U hloc hu
  exact gas_step hs (show 1 < S.L by change 1 < L; omega)
    (box_fluct hs hB hF hn (power_interval he) ha ho hl k)
    (gas_admissible hs hr hB hF hn he ha ho hl hsize hk k ht hp hg hm hb hloc hu)
    (coarse hs hK hr hB hF hn he ho hc k hsize hp ht hh)

include hl hsize hk hc ht hp hg hm in
theorem integrate_mark (hb : 0 ≤ b) (hd : 0 ≤ d) (hh : 0 < ((actual hs hn ho he κ c).stage g k).h) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let U := torus hs S g m k (ha.mul S.odd)
    Local U → End.size κ b U → ∀ W : Activities (a*S.L), Local W → End.size (2*κ) d W →
    ∀ j : Sm → ℂ, HasPowers (shell hs S k ha) (fun ζ => 1 + ‖j ζ‖) →
    (∀ Y, W Y ≠ 0 → j ∈ localRing S.L (Y.image (parent a S.L))) →
    ∀ i, At i W →
    (∫ ζ, j ζ * marked hs S g m k (ha.mul S.odd) W (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * marked hs S g m (k+1) ha (forward hs S g m k ha j W) φ := by
  intro S _ U hloc hu W hw hw' j hj hj' i hi
  exact marked_step hs (show 1 < S.L by change 1 < L; omega)
    (box_fluct hs hB hF hn (power_interval he) ha ho hl k)
    (gas_admissible hs hr hB hF hn he ha ho hl hsize hk k ht hp hg hm hb hloc hu)
    (coarse hs hK hr hB hF hn he ho hc k hsize hp ht hh) hi
    (mark_admissible hs hr hB hF hn he ha ho hl hsize hk k ht hp hg hm hb hd hloc hu W hw hw' j hj hj')

end
end ConformalQFT.Lattice.Mesh.Quotient
