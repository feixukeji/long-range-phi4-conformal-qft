import ConformalPhi4.Volume.MarkNorm

/-! Uniform one- and two-mark estimates at fixed depth. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m b c t : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {j : E3 → ℝ}
  {x y : Site (a*P.L)} {w w' : Activities (a*P.L)}

lemma torusMerge_supported (hw : Supported w) (hl : Supported w') (A : D.Dynamics P ε)
    (g m : ℝ) (n : ℕ) (j : E3 → ℝ) : Supported (torusMerge a A g m n j w w') := by
  intro X hx
  funext φ
  have hu : Supported (weighted A a j φ w) := by
    intro Y hy; funext ζ; simp [weighted,inNoise,hw Y hy]
  have hk : Supported (noiseK a A g m n φ) := by
    intro Y hy; funext ζ; simp [noiseK,inNoise,torusK_supported A g m n Y hy]
  have hm : Supported (inNoise (L := P.L) ε φ w') := by
    intro Y hy; funext ζ; simp [inNoise,hl Y hy]
  exact Slice.joint_supported _ _ (by exact_mod_cast P.L1) hk hu hm X hx

theorem marked_bounds (room : MarkRoom A) (ha : 29 ≤ a) (he : P.A*ε ≤ P.cL)
    (h : A.Critical g m) (n : ℕ) (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)
    (hw : NormBound A (2*P.κ) w b) (hu : NormBound A (2*P.κ) w' c)
    (hx : At x w) (hy : At y w') :
    let B := markBound P (markScale A j) b c
    NormBound A P.κ (torusOne a A g m n j w) B ∧
      NormBound A P.κ (torusMerge a A g m n j w w') B := by
  intro B
  have ho := (torusOne_controlled ha h n room.triple he hw.controlled hj hs).1
  have hm := (torusMerge_controlled ha h n room.triple he hw.controlled hu.controlled hj hs).1
  obtain ⟨hw,hws,k,hks,hk,hkb⟩ := hw
  obtain ⟨hu,hus,l,hls,hl,hlb⟩ := hu
  let q := markScale A j
  let T := markFactor P q b c
  have ht : 1 ≤ T := markFactor_one _ _ _ _
  let r := sourceEnvelope A j (lawAt A a)
  have hr : CubeBound (lawAt A a) r := source_cube A (lawAt_spec A a) hj
  let k₀ := bulkCost (a*P.L) A g m n
  let k₁ := discount T (fun Y => q * k Y)
  let k₂ := discount T l
  let d := k₀ + k₁ + k₂
  have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
  have hk₀ : RootBound ((P.L:ℝ)^5) k₀ (threshold P/3) := by
    have hh := (torusK_bounds room.toRoom h n ha').1
    exact hh.replace (by positivity) hh.nonneg (fun _ => le_rfl) room.bulk
  have hk₁ : RootBound ((P.L:ℝ)^5) k₁ (threshold P/3) :=
    hk.discount ht (markScale_pos A j).le (markFactor_le P q b c).1
  have hk₂ : RootBound ((P.L:ℝ)^5) k₂ (threshold P/3) := by
    have he' : 1*c ≤ threshold P/3*T := by rw [one_mul]; exact (markFactor_le P q b c).2
    simpa only [one_mul] using hl.discount ht zero_le_one he'
  have hd : RootBound ((P.L:ℝ)^5) d (threshold P) := by
    have hh := (hk₀.add hk₁).add hk₂
    exact hh.replace (by positivity) hh.nonneg (fun _ => le_rfl) (by linarith)
  have hd' : Supported d := by
    intro Y hn
    have ht' : k₀ Y = 0 := jetCost_supported (torusK_supported A g m n) _ _ _ hn
    simp only [d,Pi.add_apply,k₁,k₂,discount,ht',hks _ hn,hls _ hn,mul_zero,zero_div,add_zero]
  have hstep := marked_numerical room ha hd' hd
  let D := stepCost a P.L 12 (pCost A) (diskRate (diskRadius A)) d
  have h₀ := bulk_charge room.toRoom h n ha x y ht hr.lower
  have h₁ := charge_mark (A := A) ht hw hk.nonneg hkb hx hj y
  have h₂ := charge_second (A := A) ht hr.lower hu hl.nonneg hlb hy x
  have out {G : Sm → Activities (a*P.L)} {k' : Pol (a*P.L) ℝ}
      (hc : Charge a A x y T r G k') (hle : ∀ Y, k' Y ≤ d Y) (X) :
      JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).output (lawAt A a) (G φ) X)
        (parentCost a P.L x y T X * D X) :=
    (hc.weaken ht hr.lower hle).output ha h room.small n (lawAt_spec A a) room.triple ht hr room.disk X
  have b₀ := out h₀ (fun Y => (le_add_of_nonneg_right (hk₁.nonneg Y)).trans
    (le_add_of_nonneg_right (hk₂.nonneg Y)))
  have b₁ := out (h₀.add h₁) (fun Y => le_add_of_nonneg_right (hk₂.nonneg Y))
  have b₂ := out (h₀.add h₂) (fun Y => add_le_add (le_add_of_nonneg_right (hk₁.nonneg Y)) le_rfl)
  have b₃ := out ((h₀.add h₁).add h₂) (fun _ => le_rfl)
  constructor
  · refine mark_dominated ho (torusOne_supported hws _ _ _ _ _) ht hstep
      (x := parent a P.L x) (y := parent a P.L y) ?_
    intro X
    have ht' : 0 ≤ parentCost a P.L x y T X * D X := mul_nonneg
      (zero_le_one.trans (twoCost_one ht _ _ _)) (hstep.nonneg _)
    exact ((b₁ X).sub (b₀ X)).mono (show _ ≤ 4*(parentCost a P.L x y T X * D X) by linarith)
  refine mark_dominated hm (torusMerge_supported hws hus _ _ _ _ _) ht hstep
    (x := parent a P.L x) (y := parent a P.L y) ?_
  intro X
  exact ((((b₃ X).sub (b₁ X)).sub (b₂ X)).add (b₀ X)).mono
    (show _ ≤ 4*(parentCost a P.L x y T X * D X) by linarith)

omit [NeZero P.L] in
lemma zero_mark_bound (A : D.Dynamics P ε) (κ : ℝ) : NormBound A κ (0 : Activities a) 0 := by
  exact ⟨fun _ => Subring.zero_mem _,fun _ _ => rfl,0,fun _ _ => rfl,
    ⟨fun _ => le_rfl,fun _ => by simp [rootSum]⟩,fun _ => JetBd.zero _ _ _⟩

theorem torusOne_bound (room : MarkRoom A) (ha : 29 ≤ a) (he : P.A*ε ≤ P.cL)
    (h : A.Critical g m) (n : ℕ) (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)
    (hw : NormBound A (2*P.κ) w b) (hx : At x w) :
    NormBound A P.κ (torusOne a A g m n j w) (markBound P (markScale A j) b 0) :=
  (marked_bounds room ha he h n hj hs hw (zero_mark_bound A _) hx (y := x) (fun _ _ => rfl)).1

end
end ConformalPhi4.Volume
