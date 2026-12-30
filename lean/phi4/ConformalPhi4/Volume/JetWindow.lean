import ConformalPhi4.Volume.JetLimit

/-! Comparing the two-jets on a common chart. -/
open Finset Filter Topology MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Cluster GasLog Polymer Extraction Ins Classical

section
variable {ι μ : Type} {T : ι → ι → Prop} {T' : μ → μ → Prop}
  {Λ Γ X : Finset ι} {v : ι → ℝ} {k : Finset ι → ℝ} {θ δ : ℝ} {d : ℕ}

variable {f : ι → μ} (hf : Function.Injective f)
    (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
include hf ht

theorem outside_image_field (hx : X ⊆ Λ) {v' : μ → ℝ} (hv : ∀ i ∈ Λ, v' (f i) = v i) {k' : Finset μ → ℝ}
    (hk : ∀ Y ⊆ Λ, k' (Y.image f) = k Y) :
    outsideGas T' (Λ.image f) v' k' (X.image f) = outsideGas T Λ v k X := by
  unfold outsideGas gOut
  rw [fams_image hf ht,filter_image,sum_image (image_injective (image_injective hf)).injOn]
  refine sum_congr (filter_congr fun C hc => ?_) (fun C hc => ?_)
  · rw [forall_mem_image]
    exact forall_congr' fun Y => forall_congr' fun hy => Reindex.apart ht hx ((mem_fams.mp hc).1 Y hy)
  · rw [Reindex.union_image,← image_union,← image_sdiff _ _ hf,prod_image hf.injOn,
      prod_image (image_injective hf).injOn]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun Y hy => hk Y
      ((mem_fams.mp (mem_filter.mp hc).1).1 Y hy))
    simp only [hv _ (mem_sdiff.mp hi).1]

theorem ratio_image_field (hx : X ⊆ Λ) {v' : μ → ℝ} (hv : ∀ i ∈ Λ, v' (f i) = v i) {k' : Finset μ → ℝ}
    (hk : ∀ Y ⊆ Λ, k' (Y.image f) = k Y) :
    endRatio T' (Λ.image f) v' k' (X.image f) = endRatio T Λ v k X := by
  have he := outside_image_field hf ht (empty_subset _) hv hk
  rw [image_empty] at he
  rw [endRatio,endRatio,outside_image_field hf ht hx hv hk,he]

end

variable {a r s d : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {X : Finset Blk}
  {u v : Sm}

omit [NeZero P.L] in
lemma vPath_periodic (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (hu : u ∈ periodicSet a)
    {l : Blk} {i : Site a} (hi : residue a l = i) (t : ℝ) :
    vPath A g m n u l t = torusV a A g m n u i t := by
  have ht : t • u ∈ periodicSet a := fun x z => congrArg (t * ·) (hu x z)
  have he := bare_potential A.S.rg.hσ (NeZero.pos a) ht
    (quartic A g m n) (massTerm A g m n) (A.J.D.cov.C 0) l
  rw [potential_wc,show reduce a l.pos = i from hi,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  have e : (Real.exp (-vPath A g m n u l t) : ℂ) =
      (Real.exp (-torusV a A g m n u i t):ℂ) := by
    rw [← siteWeight_line A g m n hu,siteWeight,← wick_eq A]; exact he.symm
  exact neg_injective (Real.exp_injective (Complex.ofReal_injective e))

local instance (priority := high) jetWindowEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem window_path (h : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) (hs : 2*s+2 ≤ a)
    (hx : X ⊆ window s) (hu : u ∈ periodicSet a) :
    lineRatio Adj (chart a s) (torusV a A g m n u) (torusPath a A g m n u) (project a X) =
      plainLine A g m n u (window s) X := by
  funext t
  let f := extend (chart a s) (unchart a s)
  let p := block 0 ∘ f
  obtain ⟨hf,he⟩ := (chart_lift hs).extend
  have hi : Function.Injective p := by
    intro i j hij
    rw [← he i,← he j]
    exact congrArg _ (congrArg Blk.pos hij)
  have ht : ∀ i ∈ chart a s, ∀ j ∈ chart a s, Tch P.L (p i) (p j) ↔ Adj i j :=
    fun _ hi _ hj => (tch_same P.odd.pos 0 _ _).trans (hf.adj_iff hi hj).symm
  have hsub (Y) (hy : Y ⊆ window s) : project a Y ⊆ chart a s := by
    rw [← project_chart]; exact projection_subset a hy
  have hp (Y) (hy : Y ⊆ window s) : (project a Y).image p = Y := by
    refine Eq.trans (image_congr ?_) (chart_section hs hy)
    intro i hi
    exact congrArg (block 0) (if_pos (hsub _ hy hi))
  have ht' : t • u ∈ periodicSet a := fun x z => congrArg (t * ·) (hu x z)
  have heq := ratio_image_field hi ht (hsub _ hx)
    (v := fun i => torusV a A g m n u i t) (v' := fun l => vPath A g m n u l t)
    (k := fun Y => torusPath a A g m n u Y t) (k' := fun Y => plainPath A g m n u Y t)
    (fun i _ => vPath_periodic A g m n hu (l := p i) (i := i) (he i) t)
    (fun Y hy => congrArg Complex.re (torusK_eq h n ha (hf.mono hy) ht').symm)
  have hw := hp (window s) subset_rfl
  rw [project_chart] at hw
  rw [hw,hp _ hx] at heq
  exact congrArg Complex.ofReal heq.symm

omit [NeZero P.L] in
lemma plainLine_congr (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) {Λ : Finset Blk}
    (hw : ∀ l ∈ Λ, C2 l.pos (u-v) = 0) (X : Finset Blk) :
    plainLine A g m n u Λ X = plainLine A g m n v Λ X := by
  funext t
  have hv (i) (hi : i ∈ Λ) : vPath A g m n v i t = vPath A g m n u i t := by
    unfold vPath
    refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
    have hz := eq_zero_of_C2 (hw _ hi) 0 _ (cb_sub_cube hy)
    rw [pa_zero] at hz
    change (u:E3 → ℝ) y - (v:E3 → ℝ) y = 0 at hz
    rw [sub_eq_zero.mp hz]
  have hk (Y) (hy : Y ⊆ Λ) : plainPath A g m n v Y t = plainPath A g m n u Y t := by
    have he := restrict_zero A.S.rg.hσ (X := Y) (fun l hl => hw l (hy hl))
    rw [map_sub,sub_eq_zero] at he
    simp only [plainPath,evalData,map_smul,he]
  have ho (Z) :
      outsideGas (Tch P.L) Λ (fun i => vPath A g m n u i t) (fun Y => plainPath A g m n u Y t) Z =
      outsideGas (Tch P.L) Λ (fun i => vPath A g m n v i t) (fun Y => plainPath A g m n v Y t) Z := by
    refine sum_congr rfl fun C hC => congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun Y hY => ?_)
    · simp only [hv _ (mem_sdiff.mp hi).1]
    exact (hk _ ((mem_fams.mp (mem_filter.mp hC).1).1 Y hY)).symm
  rw [plainLine,plainLine,lineRatio,lineRatio,endRatio,endRatio,ho,ho]

theorem jet_window_compare (room : JetRoom A) (hc : A.Critical g m) (n : ℕ)
    (ha : 29 ≤ a) (hx : X ⊆ window r) (hs : r+d+1 ≤ s) (has : 2*s+2 ≤ a)
    (hu : Direction A.S.rg.t (univ : Finset (Site a)) u) (j : Fin 3) :
    dist (component j (terminalPath a A g m n u (project a X)))
      (component j (plainLine A g m n u (window s) X)) ≤ 8*boundaryCost P ε X d := by
  have hh := hx.trans (window_mono (show r ≤ s by omega))
  have H := periodic_gas_jet room hc n ha hu
  have hsub : project a X ⊆ chart a s := by rw [← project_chart]; exact projection_subset _ hh
  have hb := H.boundary (subset_univ _) hsub (chart_buffer hx hs has)
  rw [project_size has hh] at hb
  rw [terminalPath_eq hc n hu.1,← window_path hc n ha has hh hu.1]
  refine (component_dist (H.single (subset_univ _)).1 ((H.restrict (subset_univ _)).single hsub).1 j).trans ?_
  exact (mul_le_mul_of_nonneg_left hb zero_le_two).trans_eq (by unfold boundaryCost; ring)

theorem terminal_derivative_limit (room : JetRoom A) (hc : A.Critical g m) (n : ℕ)
    (hx : ∀ x ∈ X, x.lev = 0) (hv : ∀ b, C2 b v ≤ A.S.rg.t) {u : ℕ → Sm}
    (hu : ∀ᶠ q in atTop, Direction A.S.rg.t (univ : Finset (Site (q+3))) (u q))
    (he : ∀ l : Blk, l.lev = 0 → ∀ᶠ q in atTop, C2 l.pos (u q-v) = 0) (j : Fin 3) :
    Tendsto (fun q => component j (terminalPath (q+3) A g m n (u q) (project (q+3) X)))
      atTop (𝓝 (jetLimit A g m n v X j)) := by
  refine Metric.tendsto_nhds.mpr fun e hε => ?_
  obtain ⟨r,hr⟩ := (window_eventually hx).exists
  obtain ⟨d,hd⟩ := ((boundary_vanish P ε X).eventually
    (gt_mem_nhds (div_pos hε (by norm_num : (0:ℝ) < 16)))).exists
  obtain ⟨s,hs,ht⟩ := ((eventually_ge_atTop (r+d+1)).and
    (Metric.tendsto_nhds.mp (jet_limit room hc n hv hx j) _ (half_pos hε))).exists
  have hw := (eventually_all_finset (window s)).mpr (fun l hl => he l (window_lev s l hl))
  filter_upwards [hu,hw,eventually_ge_atTop (2*s+29)] with q hq hq' hq''
  have hb := jet_window_compare room hc n (by omega) hr hs (by omega) hq j
  rw [plainLine_congr A g m n hq'] at hb
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add
    (hb.trans_lt (by linarith : 8 * boundaryCost P ε X d < e/2)) ht).trans_eq (add_halves _))

end
end ConformalPhi4.Volume
