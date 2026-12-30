import ConformalPhi4.Abstract.Assembly
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Flow.FC

namespace WardInput
variable {L Δ ε : ℝ} {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : WardInput X Y V L Δ ε) (p : Range L Δ ε) {ν : Measure (Field R3)}
    [IsProbabilityMeasure ν] (lim : Convergence u ν)

include p

theorem dil_limit (f : Test) (hf : HasCompactSupport f) {a : ℝ}
    (hw : Tendsto (Function.uncurry (u.dilW f)) atTop (𝓝 a)) : a = 0 := by
  obtain ⟨hu,hi,_⟩ := u.odd.endpoints p (u.dilation f hf) hf continuous_const
  apply fixed_depth_zero hw (u.dil_id f hf) (sub_nonneg.mpr p.small.le)
    (sub_lt_self 1 p.positive) _ hu hi
  intro m
  obtain ⟨B,_,hb⟩ := u.J_decay p f hf m
  exact ⟨B,hb⟩

include lim
theorem scale_invariance : DScale Δ ν := by
  apply scale_of_laplace lim.exp
  intro f hf
  apply dilation_laplace lim.exp hf (lim.dilation f hf)
  intro t
  have hs : HasCompactSupport (scale Δ t f) :=
    HasCompactSupport.smul_left (f := fun _ => (Real.exp t)^(Δ-3))
      (hf.comp_homeomorph (dil t).toHomeomorph)
  exact u.dil_limit p _ hs ((lim.dilation f hf).mixed.tendsto_at (Set.mem_univ t))

theorem special_identity (b : R3) (f g : Test) (hf : HasCompactSupport f)
    (hg : ∀ x, g x = deltaStar Δ b f x) : ∫ φ, φ g * Real.exp (φ f) ∂ν = 0 := by
  obtain ⟨C,hC,hT⟩ := u.spatial p f hf
  let z := u.special b f hf
  obtain ⟨hu,hi,_⟩ := u.odd.endpoints p z hf (by fun_prop)
  rcases lim.special b f g hf hg with ⟨w,h₁,h₂⟩ | ⟨k,hk,hk'⟩
  case inr =>
    apply TruncatedWard.ward (b := b) _ (lim.exp f hf)
    exact {
      T := fun n _ => u.point f n (k n)
      Cx := fun n _ => z.cut.uv n (k n) + z.cut.ir n (k n)
      Ix := fun _ _ => 0
      W := fun n _ => u.specialW b f n (k n)
      W' := fun n => u.specialW b f n (k n)
      C := C
      q := 1-ε
      p := 3+2*Δ-3*η
      C_nonneg := hC
      q_nonneg := sub_nonneg.mpr p.small.le
      q_lt_one := sub_lt_self 1 p.positive
      p_gt := by norm_num; exact p.moment
      identity := fun n _ => by
        rw [z.cut.identity,add_zero,add_assoc]
      decay := fun n _ => hT n (k n)
      Cx_small := fun δ hδ => by
        obtain ⟨N,hN⟩ := hu _ (half_pos hδ)
        obtain ⟨M,hM⟩ := hi _ (half_pos hδ)
        obtain ⟨i,hi⟩ := eventually_atTop.mp (hk.eventually (eventually_ge_atTop M))
        refine ⟨max i N,fun n hn _ => (abs_add_le _ _).trans ?_⟩
        have h₀ := hn
        exact (add_le_add (hN _ ((le_max_right _ _).trans h₀) _)
          (hM _ (hi _ ((le_max_left _ _).trans h₀)) _)).trans_eq (add_halves δ)
      Ix_small := fun _ hδ => ⟨0,fun _ _ _ => by simpa using hδ.le⟩
      lim_m := fun _ => tendsto_const_nhds
      lim_N := hk' }
  apply TruncatedWard.ward (b := b) _ (lim.exp f hf)
  exact {
    T := fun n => u.point f n
    Cx := fun n => z.cut.uv n
    Ix := fun n => z.cut.ir n
    W := fun n => u.specialW b f n
    W' := fun n => w n
    C := C
    q := 1-ε
    p := 3+2*Δ-3*η
    C_nonneg := hC
    q_nonneg := sub_nonneg.mpr p.small.le
    q_lt_one := sub_lt_self 1 p.positive
    p_gt := by norm_num; exact p.moment
    identity := fun n m => z.cut.identity n m
    decay := hT
    Cx_small := hu
    Ix_small := hi
    lim_m := h₁
    lim_N := h₂ }

/-- The two fields required in TheoremDStatement, including arbitrary positive
dilations and all Schwartz finite-dimensional distributions. -/
theorem ward : DScale Δ ν ∧ DExpWard Δ ν :=
  ⟨u.scale_invariance p lim,lim.exp,u.special_identity p lim⟩
end WardInput
end ConformalPhi4.Abstract
