import ConformalPhi4.Volume.RootJet

/-! A derivative supported off a window must reach the hole. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling GasLog Jet Classical

variable {a σ : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {f : Sm}
  {d : ℕ} {X Y Γ Λ : Finset Blk}

lemma restrict_zero (hσ : 2 ≤ σ) (hf : ∀ x ∈ X, C2 x.pos f = 0) :
    restrictSmooth σ hσ X f = 0 := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext x
  apply WithLp.ofLp_injective
  funext b
  change smoothL2 x.val (pa b.val f) = 0
  apply Lp.ext
  filter_upwards [smoothL2_ae x.val (pa b.val f),ae_restrict_mem (cb_meas x.val),
    Lp.coeFn_zero ℝ 2 (volume.restrict (cb x.val))] with y h hy hz
  rw [h,eq_zero_of_C2 (hf _ x.property) _ _ (cb_sub_cube hy)]
  exact hz.symm

omit [NeZero P.L] in
lemma vPath_fixed (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    {x : Blk} (hf : C2 x.pos f = 0) (s : ℝ) :
    vPath A g m n f x s = vPath A g m n f x 0 := by
  unfold vPath
  refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
  have he := eq_zero_of_C2 hf 0 y (cb_sub_cube hy)
  rw [pa_zero] at he
  rw [he,mul_zero,zero_mul]
omit [NeZero P.L] in

lemma plain_fixed (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (hf : ∀ x ∈ Γ, C2 x.pos f = 0) :
    FixedOn Γ (vPath A g m n f) (plainPath A g m n f) := by
  refine ⟨fun x hx => vPath_fixed A g m n (hf x hx),fun Y hy s => ?_⟩
  have he := restrict_zero A.S.rg.hσ (X := Y) (fun y h => hf y (hy h))
  simp only [plainPath,evalData,map_smul,he,smul_zero]

lemma torus_fixed (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) {Γ : Finset (Site a)}
    (hf : ∀ b : Grid, reduce a b ∈ Γ → C2 b f = 0) :
    FixedOn Γ (torusV a A g m n f) (torusPath a A g m n f) := by
  refine ⟨fun x hx => vPath_fixed (x := block 0 (rep x)) A g m n (hf (rep x) (by rwa [reduce_rep])),
    fun Y hy s => ?_⟩
  obtain ⟨F,_,he⟩ := torusK_local A g m n Y
  have eq : observe (region 1 Y) (s • f) = observe (region 1 Y) ((0:ℝ) • f) := by
    funext x
    obtain ⟨b,hb,hh⟩ := x.property
    have hmem : WithLp.ofLp x.val ∈ cube b := mem_cube.mpr fun i => by
      simpa only [Nat.cast_one,one_mul] using hh i
    have hz := eq_zero_of_C2 (hf b (hy hb)) 0 _ hmem
    rw [pa_zero] at hz
    change s * (f:E3 → ℝ) x.val.ofLp = 0 * (f:E3 → ℝ) x.val.ofLp
    rw [hz,mul_zero,zero_mul]
  rw [torusPath,torusPath,he,Function.comp_apply,Function.comp_apply,eq]

theorem terminal_extra_root (room : JetRoom A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a)
    (hf : Direction A.S.rg.t (univ : Finset (Site a)) f) {X Γ : Finset (Site a)}
    (hx : X ⊆ Γ) (hd : Buffered Adj univ Γ X d) (hs : ∀ b : Grid, reduce a b ∈ Γ → C2 b f = 0) :
    let r := terminalPath a A g m n f X
    ‖deriv r 0‖ + ‖deriv (deriv r) 0‖/2 ≤
      2^X.card * (8/Real.log 2) * (6*endCost P ε/2^d) := by
  rw [terminalPath_eq hc n hf.1]
  exact (periodic_gas_jet room hc n ha hf).extra_root (subset_univ _) hx hd (torus_fixed A g m n hs)

omit [NeZero P.L] in
theorem plain_extra_root (room : JetRoom A) (hc : A.Critical g m) (n : ℕ)
    (hf : ∀ b, C2 b f ≤ A.S.rg.t) (hl : ∀ x ∈ Λ, x.lev = 0) (hΓ : Γ ⊆ Λ)
    (hx : X ⊆ Γ) (hd : Buffered (Tch P.L) Λ Γ X d) (hs : ∀ x ∈ Γ, C2 x.pos f = 0) :
    let r := plainLine A g m n f Λ X
    ‖deriv r 0‖ + ‖deriv (deriv r) 0‖/2 ≤
      2^X.card * (8/Real.log 2) * (6*endCost P ε/2^d) :=
  (plain_gas_jet room hc n hf hl).extra_root hΓ hx hd (plain_fixed A g m n hs)

end
end ConformalPhi4.Volume
