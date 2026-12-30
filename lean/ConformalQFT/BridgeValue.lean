import ConformalQFT.BridgeLinear
import ConformalQFT.BridgeAgree

/-! The scalar and insertion give the exact integral after each step.
In particular no normalized source is needed at the change of shell. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported JetBd reg Controlled Slice Adj At Marked
  parent down inNoise localRing Carries project atField wrap)
open Mesh.Quotient (PairData insertNoise insert_at error)
open Mesh.Quotient.Marks (local_plus local_minus smul_local)
open FluctuationLaw (smearSource smearSource_measurable)
open Cluster Polymer Extraction Ins Reblock
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] RG.Shell.step Volume.fibreLoss Dg

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε c : ℝ} (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] {B : Finset Blk} {u : E3 → ℝ} {H : Sm}

lemma seed_split {K : Activities a} (hl : Local K) (h : Volume.Confined B H) (φ : Sm) :
    gas A y c K (φ+wrap a h.compact) = marked A y c K (seed A y c K B (wrapped h a)) φ := by
  rw [Agree.wrap_eq,gas,← Volume.unit _ _ (project a B),marked]
  refine sum_congr rfl fun X _ => ?_
  rw [Volume.unit_local (subset_univ X)]
  by_cases hb : project a B ⊆ X
  swap
  · have hz : seed A y c K B (wrap a h.compact) X φ = 0 :=
      by_contra fun hn => hb (Volume.unit_contains hn)
    simp only [atField,seed] at hz ⊢
    rw [hz,zero_mul]
    exact mul_eq_zero_of_left hz _
  refine congrArg (_ * ·) (gOut_congr Volume.adj_refl ?_ fun Y _ hd =>
    hl.off h (Disjoint.mono_left hb hd) φ)
  intro i _ hi
  have hd : Disjoint (project a B) {i} := disjoint_singleton_right.mpr fun hm => hi (hb hm)
  let : MeasurableSpace Sm := MeasurableSpace.comap (Volume.observe (Volume.region 1 {i})) inferInstance
  have hm := (Volume.sees_self {i}).bare (A.S.rg.gbar+y.1) y.2.1 c (mem_singleton_self i)
  obtain ⟨f,_,hf⟩ := hm.exists_eq_measurable_comp
  exact (congrFun hf (φ + wrap a h.compact)).trans
    ((congrArg f (Volume.wrap_off h hd φ)).trans (congrFun hf φ).symm)

lemma unit_mark (c : ℝ) (K : Activities a) (B : Finset Blk) (φ : Sm) :
    marked A y c K (seed A y c K B 0) φ = gas A y c K φ := by
  have h : atField (seed A y c K B 0) φ =
      unitA Adj univ (onSite A y c φ) (atField K φ) (project a B) := by
    funext X
    rw [atField,seed,add_zero,Volume.unit_local (subset_univ X)]
  rw [marked,h,Volume.unit]; rfl

lemma marked_affine (c : ℝ) (K U V W : Activities a) (z w : ℂ) (φ : Sm) :
    marked A y c K ((U - z • V) + w • W) φ =
      (marked A y c K U φ - z * marked A y c K V φ) + w * marked A y c K W φ := by
  simp only [marked,Marked,insertOne,atField,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_sum,mul_assoc]

variable [NeZero P.L] {K W : Activities (a*P.L)} {γ : Measure Sm} {φ : Sm}
    {j : Sm → ℂ}

lemma forward_local (hl : Periodic J.D.Γ ((a:ℝ)*P.L) γ) (hk : Local K)
    (hw : Local W) (hj : Measurable j) :
    Local (forward A J y γ K j W) := by
  apply Volume.local_of_parametric
  intro β _ v X hv
  let U := fun t => inNoise (L := P.L) ε (v t) K
  let V := fun t => U t + insertNoise P.L ε (v t) j W
  refine Measurable.sub (output_meas A J y hl hv (K := V) ?_)
    (output_meas A J y hl hv (K := U) ?_)
  · intro Y hy
    have hs := hv.down_add P.odd ε (parent_subset hy)
    exact (hk.eval hs).add ((hj.comp measurable_snd).mul (hw.eval hs))
  exact fun _ hy => hk.eval (hv.down_add P.odd ε (parent_subset hy))

lemma transfer_local (hl : Periodic J.D.Γ ((a:ℝ)*P.L) γ) (hk : Local K)
    {p : PairData (a*P.L)} (hw : Local p.2) {f : Sm → ℝ} (hf : Measurable f) :
    Local (transfer A J y γ K B f p).2 :=
  local_plus (local_minus (forward_local A J y hl hk hw hf.exp.complex_ofReal)
    (smul_local (seed_local A _ (update_local A J y hl hk) _ _) _))
    (smul_local (forward_local A J y hl hk (seed_local A _ hk _ _)
      (hf.exp.complex_ofReal.sub measurable_const)) _)

lemma marked_step (hl : GoodLaw A J a γ) (ha : 29 ≤ a)
    (hy : A.S.rg.size y ≤ 1) (hk : Uniform A K) (hp : φ ∈ DCutoff.periodicSet a)
    (hw : Controlled (2*P.κ) W) {i : Volume.Site (a*P.L)} (hi : At i W)
    (ht : Volume.HasPowers γ (fun ζ => 1+‖j ζ‖))
    (hj : ∀ Y, W Y ≠ 0 → j ∈ localRing P.L (Y.image (parent a P.L))) :
    let F := fun ζ => j ζ * marked A y (J.D.cov.C 0) K W (down P.L ε φ + ζ)
    Integrable F γ ∧ (∫ ζ, F ζ ∂γ) = vac A J y a *
      marked A (J.flow.f y) (J.D.cov.Cp 0) (update A J y γ K) (forward A J y γ K j W) φ := by
  intro F
  have E := periodic_fluct P.odd.pos (by omega : 3 ≤ a) hl.1
  have h := admit_gas A J y hl hy hk hp
  have h' := admit_mark A J y hl hy hk hp hw ht hj
  let s := portion A J y a φ
  let V := inNoise (L := P.L) ε φ K
  let R := insertNoise P.L ε φ j W
  have hr : At i R := insert_at hi _ _ _
  have he : F = Marked s.fine V R := by
    funext ζ
    rw [Volume.mark_eval]
    simp_rw [show (fun i => s.fine i ζ) = _ from fine_eq A J y φ ζ]
    simp only [F,V,R,marked,Marked,insertOne,atField,insertNoise,inNoise,Pi.mul_apply,
      mul_sum,mul_assoc]
    rfl
  rw [he]
  constructor
  · have he' : Marked s.fine V R = Volume.Z s.fine (V+R) - Volume.Z s.fine V := by
      rw [Volume.Z,Volume.Z,Volume.gas_add Volume.adj_refl (fun _ _ => Volume.adj_symm) _ _ _ hr,
        add_sub_cancel_left]; rfl
    rw [he']
    exact (Mesh.Quotient.integrable_slice E h').sub (Mesh.Quotient.integrable_slice E h)
  have hu := Mesh.Quotient.step_marked (by exact_mod_cast P.L1) E (p_local A J y φ) h h' hr
  rw [total_eq,coarse A J y ha (A.S.rg.input_adm A.budget.box hy) φ hp] at hu
  exact hu

theorem value_step (hl : GoodLaw A J a γ) (ha : 29 ≤ a)
    (hy : A.S.rg.size y ≤ 1) (hk : Uniform A K) (hp : φ ∈ DCutoff.periodicSet a)
    (hb : B.Nonempty) (hj : Volume.Located B u) {p : PairData (a*P.L)}
    (hc : Carries p.2 B) (hw : Controlled (2*P.κ) p.2)
    (hu : Controlled (2*P.κ) (seed A y (J.D.cov.C 0) K B 0)) :
    (∫ ζ, value A y (J.D.cov.C 0) K (smearSource u) p (down P.L ε φ+ζ) ∂γ) =
      vac A J y a * value A (J.flow.f y) (J.D.cov.Cp 0) (update A J y γ K)
        (smearSource u ∘ down P.L ε) (transfer A J y γ K B (smearSource u) p) φ := by
  have := hl.1.1
  obtain ⟨x,hx⟩ := hb
  obtain ⟨hga,hz⟩ := hl.1.centered.source hj.1
  have ht := source_powers (smearSource_measurable hj.1) hga hz
  let U := seed A y (J.D.cov.C 0) K B 0
  have hv : Carries U B := seed_carries A y _ K B 0
  obtain ⟨hi,he⟩ := gas_step A J y hl ha hy hk hp
  obtain ⟨hi₁,he₁⟩ := marked_step A J y hl ha hy hk hp hw (hc x hx) ht.1
    (source_mem P.odd hc hj)
  obtain ⟨hi₂,he₂⟩ := marked_step A J y hl ha hy hk hp hu (hv x hx) ht.2
    (fun Y hY => Subring.sub_mem _ (source_mem P.odd hv hj Y hY) (Subring.one_mem _))
  let f := smearSource u
  let η := down P.L ε φ
  let Z := fun ζ => gas A y (J.D.cov.C 0) K (η+ζ)
  let T := fun (v : Sm → ℂ) W ζ => v ζ * marked A y (J.D.cov.C 0) K W (η+ζ)
  have hsum (ζ) : f (η+ζ) = f η + f ζ := by
    change (∫ x, u x * ((η:E3 → ℝ) x + (ζ:E3 → ℝ) x)) = _
    simp_rw [mul_add]
    exact integral_add (hj.1.mul_cont (sm_cont η)).integrable (hj.1.mul_cont (sm_cont ζ)).integrable
  have e (ζ) : value A y (J.D.cov.C 0) K f p (η+ζ) =
      Mesh.Quotient.exponent f η * (p.1 * Z ζ + T (Mesh.Quotient.exponent f) p.2 ζ +
        p.1 * T (error f) U ζ) := by
    simp only [value,Z,T,U,unit_mark,error,Pi.sub_apply,Pi.one_apply,Mesh.Quotient.exponent,
      hsum,Real.exp_add,Complex.ofReal_mul]
    ring
  change (∫ ζ, value A y (J.D.cov.C 0) K f p (η+ζ) ∂γ) = _
  simp_rw [e]
  unfold Z T η f
  erw [integral_const_mul,integral_add ((hi.const_mul p.1).add hi₁) (hi₂.const_mul p.1),
    integral_add (hi.const_mul p.1) hi₁,integral_const_mul,integral_const_mul,he,he₁,he₂]
  simp only [value,transfer,marked_affine,unit_mark,Mesh.Quotient.exponent,Function.comp_apply]
  ring

end
end ConformalQFT.Lattice.Bridge
