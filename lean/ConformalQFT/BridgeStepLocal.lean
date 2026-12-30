import ConformalQFT.BridgeStepCoarse

/-! Parameter measurability for the slice also applies when the support
winds around the torus. No choice of a lift enters the argument. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Slice parent down inNoise Sees rep)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  {γ : Measure Sm} (law : Periodic J.D.Γ ((a:ℝ)*P.L) γ)
  {β : Type} [MeasurableSpace β] {v : β → Sm} {X : Finset (Volume.Site a)}

lemma p_local (φ : Sm) (i : Volume.Site (a*P.L)) :
    (portion A J y a φ).p i ∈ Volume.localRing P.L {parent a P.L i} := by
  have hv : (fun _ : Sm => (portion A J y a φ).v i) ∈ Volume.localRing P.L {parent a P.L i} :=
    ⟨fun _ => (portion A J y a φ).v i,measurable_const,rfl⟩
  exact (Volume.localRing P.L {parent a P.L i}).sub_mem (Volume.bare_local P.odd _ _ _ _ _) hv

omit [NeZero P.L] in
lemma factor_meas (hv : Sees v X) {i : Volume.Site a} (hi : i ∈ X) (W : Finset (Volume.Site a)) :
    Measurable fun t => (portion A J y a (v t)).factor W i := by
  let l := Volume.block 1 (rep i)
  let Y := Volume.lifted 1 (rep i) W
  have hr : Volume.Reads l v := by
    intro z hz
    refine hv (DCutoff.euclid z) ⟨rep i,by rwa [Volume.reduce_rep],fun j => ?_⟩
    simp only [Nat.cast_one,one_mul]
    exact mem_cube.mp (cb_sub_cube (cubeInterior_subset_cb l hz)) j
  have H := A.trace_bound (X := {l}) (i := 1) (by simp [l,Volume.block])
  have ht : Regular (stepF₁ P.L ε J.D.cov J.M.P (A.S.rg.input y) Y l) :=
    H.extract_regular J.D P.odd _ Y _
  exact (measurable_const.add (hr.apply ht)).cexp

section
attribute [local instance high] siteEq

lemma v_meas (hv : Sees v X) {i : Volume.Site (a*P.L)} (hi : parent a P.L i ∈ X) :
    Measurable fun t => (portion A J y a (v t)).v i := by
  have he : Sees (fun t => down P.L ε (v t)) {i} := by
    intro x hx
    have hy : ({i} : Finset _).image (parent a P.L) ⊆ X := by simpa
    exact measurable_const.mul (hv _ (Volume.rescale_region P.odd.pos (Volume.region_parent P.odd hy hx)))
  exact he.bare _ _ _ (mem_singleton_self _)

lemma p_meas (hv : Sees v X) {i : Volume.Site (a*P.L)} (hi : parent a P.L i ∈ X) :
    Measurable fun t : β × Sm => (portion A J y a (v t.1)).p i t.2 := by
  have hy : ({i} : Finset _).image (parent a P.L) ⊆ X := by simpa
  exact ((hv.down_add P.odd ε hy).bare _ _ _ (mem_singleton_self _)).sub
    ((v_meas A J y hv hi).comp measurable_fst)

end

include law
theorem output_meas (hv : Volume.Sees v X) {K : β → Activities (a*P.L)}
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Measurable fun t : β × Sm => K t.1 Y t.2) :
    Measurable fun t => (portion A J y a (v t)).output γ (K t) X := by
  have := law.1
  let : DecidableEq (Volume.Site a) := siteEq a
  let s := fun t => portion A J y a (v t)
  have hg (i) (hi : i ∈ X) : Measurable fun t => (s t).grouped i :=
    Finset.measurable_prod _ fun x hx => v_meas A J y hv ((mem_filter.mp hx).2.symm ▸ hi)
  have ha : Measurable fun t => ∏ i ∈ X, (s t).vac i := by
    simp only [s,Slice.vac,portion]
    exact measurable_const
  refine ha.inv.mul (Volume.extract_meas (T := Volume.Adj) univ (Volume.small a) X
    (F := fun t => (s t).factor) (K := fun t => (s t).integrated γ (K t))
    hg ?_ (fun _ hi W => factor_meas A J y hv hi W))
  exact fun _ hy => Volume.integrated_meas (s := s) (K := K) (fun _ hi => v_meas A J y hv hi)
    (fun _ hi => p_meas A J y hv hi) (fun Y hY => hk Y (parent_subset hY)) hy

theorem update_local {K : Activities (a*P.L)} (hk : Local K) :
    Local (update A J y γ K) := by
  apply Volume.local_of_parametric
  intro β _ v X hv
  exact output_meas A J y law hv (K := fun t => inNoise (L := P.L) ε (v t) K)
    (fun Y hy => hk.eval (hv.down_add P.odd ε (parent_subset hy)))

end
end ConformalQFT.Lattice.Bridge
