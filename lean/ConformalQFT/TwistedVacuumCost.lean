import ConformalQFT.TwistedExtractBound

/-! A small vacuum correction per block suffices on arbitrary large
supports. The loss of two per block is already in the extracted cost. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Slice small diskRate jpCost atCost rep upper)
open Cluster Polymer Extraction Reblock Ins ActBound
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200
set_option Elab.async false
local instance (priority := high) vacCostEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {δ : ℝ} {a : ℕ} [NeZero a] {S : System} {g m : ℝ}

lemma product_delta {ι : Type} (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (T : Finset ι)
    {v : ι → ℂ} (hv : ∀ i, ‖v i - 1‖ ≤ δ) :
    ‖∏ i ∈ T, v i‖ ≤ 2^T.card ∧ ‖(∏ i ∈ T, v i)-1‖ ≤ δ*(2^T.card - 1) := by
  have hv' (i) : ‖v i‖ ≤ 2 := by
    have h := norm_add_le (v i - 1) 1
    rw [sub_add_cancel,norm_one] at h
    linarith [hv i,hδ.2]
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    refine ⟨(norm_mul_le ..).trans (mul_le_mul (hv' i) ih.1 (norm_nonneg _) zero_le_two),?_⟩
    rw [show v i * (∏ i ∈ T, v i) - 1 =
      v i * ((∏ i ∈ T, v i)-1) + (v i-1) by ring]
    exact (norm_add_le ..).trans ((add_le_add ((norm_mul_le ..).trans
      (mul_le_mul (hv' i) ih.2 (norm_nonneg _) zero_le_two)) (hv i)).trans_eq (by ring))

def vacuumFactor (S : System) (g m : ℝ) (k : ℕ) (X : Finset (Volume.Site a)) :=
  (∏ i ∈ X, (slice S g m k a 0).vac i)⁻¹

lemma vacuum_cost (k : ℕ) (ha : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (hu : S.Tuned g m) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hb : ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ δ/2)
    (X : Finset (Volume.Site a)) :
    ‖vacuumFactor S g m k X‖ ≤ 2^X.card ∧
      ‖vacuumFactor S g m k X-1‖ ≤ δ*2^X.card := by
  let v := fun i => ((slice S g m k a 0).vac i)⁻¹
  have hv (i) : ‖v i-1‖ ≤ δ := by
    have hv := (slice S g m k a 0).blockE_eq (f := rep) Volume.reduce_rep S.odd ha i
    have he := block_e (a := a) k ha ht hu 0 (x := upper rep i) rfl
    rw [he] at hv
    unfold v
    rw [← hv,← Complex.exp_neg]
    have hh := hb (upper rep i) rfl
    refine (Complex.norm_exp_sub_one_le (by rw [norm_neg]; linarith [hδ.2])).trans ?_
    rw [norm_neg]; linarith
  rw [vacuumFactor,← prod_inv_distrib]
  obtain ⟨h₁,h₂⟩ := product_delta hδ X hv
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hδ.1.le)⟩

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    [NeZero S.L] (k : ℕ) (ha : Odd a)

def perturbed (g m : ℝ) (j : Sm → ℂ) (W : Activities (a*S.L)) (φ : Sm) :=
  (slice S g m k a φ).integrated (shell hs S k ha)
    (background hs S g m k ha φ + insertNoise S.L S.ε φ j W)

def plain (g m : ℝ) (φ : Sm) := fun X => ordinary hs S g m k ha X φ

def differenceAt (g m : ℝ) (j : Sm → ℂ) (W : Activities (a*S.L))
    (X : Finset (Volume.Site a)) (φ : Sm) :=
  Extraction.act Adj spanAt (options a)
    (changed (baseLog S g m k) (counterLog S g m k) (perturbed hs k ha g m j W)
      (plain (S := S) hs k ha g m) φ) X

lemma forward_eq (g m : ℝ) (j : Sm → ℂ) (W : Activities (a*S.L))
    (X : Finset (Volume.Site a)) {φ : Sm} (hp : twistedField a φ) :
    forward hs S g m k ha j W X φ = vacuumFactor S g m k X * differenceAt hs k ha g m j W X φ := by
  let t := slice S g m k a φ
  have hv : t.vac = (slice S g m k a 0).vac := by
    funext i; simp only [t,Slice.vac,slice]
  have hw : t.grouped = fun i => Complex.exp (baseLog S g m k φ i) :=
    funext (grouped S g m k hp)
  have hf : t.factor = fun W i => Complex.exp (counterLog S g m k φ W i) :=
    funext fun W => funext (factor_eq S g m k φ W)
  rw [forward,Slice.linear,Pi.sub_apply,Slice.output,Slice.output,← mul_sub]
  dsimp only [t] at hv hw hf
  rw [hv,hw,hf,difference]
  rfl

lemma response_off (g m : ℝ) {W : Activities (a*S.L)} {i : Volume.Site (a*S.L)} (hi : At i W)
    (j : Sm → ℂ) (φ : Sm) (Y : Finset (Volume.Site a)) (hy : Volume.parent a S.L i ∉ Y) :
    perturbed hs k ha g m j W φ Y = plain (S := S) hs k ha g m φ Y := by
  have ht := insert_at hi S.ε φ j
  let U := background hs S g m k ha φ
  have he : At i (U + insertNoise S.L S.ε φ j W - U) := by rw [add_sub_cancel_left]; exact ht
  exact Volume.integrated_off (q := Volume.parent a S.L) (T' := Adj) (T := Adj)
    (v := (slice S g m k a φ).v) (p := (slice S g m k a φ).p) (Λ := univ)
    (E := fun f : Sm → ℂ => ∫ ζ, f ζ ∂shell hs S k ha) he hy

lemma direct_at (g m : ℝ) {W : Activities (a*S.L)} {i : Volume.Site (a*S.L)} (hi : At i W)
    (j : Sm → ℂ) : At (Volume.parent a S.L i) (direct hs S g m k ha j W) := by
  intro X hx
  funext φ
  refine sum_eq_zero fun Y hY => ?_
  have h : i ∉ Y := fun h => hx (by
    rw [← (mem_filter.mp hY).2]; exact mem_image_of_mem _ h)
  simp only [hi Y h,Pi.zero_apply,mul_zero,integral_zero,zero_mul]

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
