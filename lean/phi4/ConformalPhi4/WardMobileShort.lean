import ConformalPhi4.WardMobileValues

/-! Short steps at the full translated support. The merged mark
already lies at the point anchor and needs no extra prefix. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} {q : Track F n odd} (hq : q.Fits b)
  (V : MobileSource A g m C B U M T K n r x f)
variable (S : MobileSetup F U R M T K r x f)
namespace MobileSource

def cost (q : Track F n odd) (b : ℕ → ℝ) (l i : ℕ) :=
  Abstract.Pieces K σ ρ₀ i l odd (K*b i*Abstract.reach P.L ‖x‖ i)
    (V.c (i+1)-V.c i) (V.c i) (V.b i) (V.e i)
    (V.c i * single q r x f l i + V.pair q l i -
      (V.c (i+1) * single q r x f l (i+1) + V.pair q l (i+1) +
        q.α i*(V.c (i+1)*Z (i+1) A g m n l r x f + V.src l (i+1))))


include S hq in
theorem short (hi : i < mobileDepth r) (hl : i < l) : V.cost q b l i := by
  obtain ⟨hc,hd,he,hc',hw,hw'⟩ := V.early i hi
  have ht := mobile_early F.critical F.units S.ctx.ready S.test S.radius S.mass_le n hi.le
  obtain ⟨hz,⟨u,hu,h₁⟩,h₂⟩ := ht
  rw [← hu] at hz h₂
  have hκ : (if i = 0 then 2*P.κ else P.κ) = P.κ ∨
      (if i = 0 then 2*P.κ else P.κ) = 2*P.κ := by split <;> simp
  have hb := (large_double hκ).trans h₂
  let a := mobilePrefix D U M T r
  have ha : 0 ≤ a := by have := start_pos D P M r; unfold a mobilePrefix; positivity
  have hδ := (MobileSetup.distance P x r i).2
  have hh := S.located i
  obtain ⟨z,hz',heq⟩ := S.ctx.mobile_bill (mobile_region P x r i).2.1 hh (S.bound i)
    (h₁.double hκ) hz ha hb (q.v i) (hq i).1.size_le hδ (q.v (i+1)) (hq i).2
    (n+i) (l-(i+1)) (q.step i)
  have hj' := nextSource_BC (zero_lt_one.trans P.L1) (scalingDimension ε) hh.1
  have hq' := F.actual_joined S.ctx.links.input S.ctx.cuts S.ctx.links.normalized S.ctx.room
    S.total (next_mass A (S.source_mass i)) S.ctx.ready.source S.ctx.small hj' S.price
    (n+i+1) (l-(i+1)) z
  have hstep : V.c (i+1) * single q r x f l (i+1) + V.pair q l (i+1) +
      q.α i*(V.c (i+1)*Z (i+1) A g m n l r x f + V.src l (i+1)) =
      V.pair q l (i+1) + q.α i * V.src l (i+1) := by rw [hc',zero_mul,zero_add,zero_mul,zero_add]
  rw [cost,hstep,hc,hc',hd,he,zero_mul,zero_add,sub_zero]
  have hh' : V.pair q l i - (V.pair q l (i+1) + q.α i * V.src l (i+1)) =
      result A g m (n+i+1) (l-(i+1))
        (nextSource P.L (scalingDimension ε) (atSource A f i)) z := by
    rw [pair,pair,src,hw',hw,← hu,next_at,← Nat.add_assoc n i 1,show l-i=l-(i+1)+1 by omega]
    exact heq
  rw [hh']
  have hp := S.budget.kn
  have h₀ := (hq i).1.1
  have hh₀ : 0 ≤ Abstract.reach P.L ‖x‖ i := by unfold Abstract.reach; positivity
  refine early_pieces_of_joined odd _ 0 a 0 (shell_bounds A).1.le ha (by positivity) ?_
    (hq'.mono (even_contract z) le_rfl)
  have hprice := collisionPrice_pos U T zero_le_one
  let r' := 2*(blocks r).card
  have hr' : 0 < reachPrice r' := by unfold reachPrice; positivity
  have hdist := reach_bound P.odd.pos r' i x (i+1) le_rfl
  refine hz'.trans ?_
  calc
    _ ≤ collisionPrice U T 1 * (reachPrice r' * Abstract.reach P.L ‖x‖ i) * a * b i := by gcongr
    _ = collisionPrice U T 1 * reachPrice r' * b i * Abstract.reach P.L ‖x‖ i * a := by ring
    _ ≤ _ := by have := S.early; gcongr

end MobileSource
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
