import ConformalQFT.MeshSectionLimit

/-! Limits of local subtractions, including the three mixed coefficients
and the fourth-power vacuum integral. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap Real
open private point_shrink from ConformalQFT.MeshShrink
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ι : Type} {l : Filter ι} {W : Finset Blk} {L : ℕ} {a x : Blk}
    {F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (ho : Odd L) (hl : 1 < (L:ℝ))

private def reads (φ : Patch {a}) (y : E3) := (blockValue φ y,fun j => blockPartial φ j y)

private lemma reads_limit {φ : ι → Patch {a}} {ψ : Patch {a}} (hφ : Tendsto φ l (𝓝 ψ))
    {y : ι → E3} {z : E3} (hz : z ∈ cb a) (hy : Tendsto y l (𝓝 z))
    (hm : ∀ i, y i ∈ cb a) :
    Tendsto (fun i => reads (φ i) (y i)) l (𝓝 (reads ψ z)) := by
  have h (m) := trace_limit ⟨a,Finset.mem_singleton_self a⟩ m hφ (cb_sub_cube hz) hy
    (Eventually.of_forall fun i => cb_sub_cube (hm i))
  exact (h _).prodMk_nhds (tendsto_pi_nhds.mpr fun _ => h _)

private lemma reads_bound {φ : Patch {a}} {R : ℝ} (hφ : directionNorm 6 (by decide) {a} φ ≤ R)
    {z : E3} (hz : z ∈ cb a) : ‖reads φ z‖ ≤ R := by
  have h (m) := (trace_le_direction φ ⟨a,Finset.mem_singleton_self a⟩ m (cb_sub_cube hz)).trans hφ
  rw [reads,Prod.norm_def]
  exact max_le (h _) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (h (zeroIndex 2)))).mpr
    fun _ => h _)

private def mixedPoly (L : ℕ) (d : ℝ) (p : (Fin 6 → ℂ) × ℝ × (Fin 3 → ℝ)) :=
  extractionPolynomial p.1 ((L:ℝ)^(-d)*p.2.1) (fun j => (L:ℝ)^(-d-1)*p.2.2 j)

private lemma mixedPoly_cont (L : ℕ) (d : ℝ) : Continuous (mixedPoly L d) := by
  unfold mixedPoly extractionPolynomial
  fun_prop

attribute [local irreducible] sites

include ho in
private lemma mixed_seq (d : ℝ) (hx : up (L := L) x = a)
    {N : ℕ → ℕ} (hN : ∀ n, Odd (N n)) (ht : Tendsto N atTop atTop)
    {φ : ℕ → Patch {a}} {ψ : Patch {a}} (hφ : Tendsto φ atTop (𝓝 ψ))
    {b : ℕ → Fin 6 → ℂ} {b' : Fin 6 → ℂ} (hb : Tendsto b atTop (𝓝 b')) :
    Tendsto (fun n => (∑ z ∈ sites (N n) x.pos, extractionValue (N n) L d (b n) (φ n) z) /
      (N n:ℂ)^3) atTop (𝓝 (∫ y in cb x, extractionPolynomial b'
        ((L:ℝ)^(-d)*blockValue ψ ((L:ℝ)⁻¹ • y))
        (fun j => (L:ℝ)^(-d-1)*blockPartial ψ j ((L:ℝ)⁻¹ • y)))) := by
  obtain ⟨R,_,hR⟩ := direction_bounded hφ
  have hm (y) (hy : y ∈ cb x) : (L:ℝ)⁻¹ • y ∈ cb a := by
    rw [← hx]
    exact shrink_cb ho x ⟨_,hy,rfl⟩
  let f := fun n z => (b n,reads (φ n) (point (N n*L) z).ofLp)
  let g := fun y => (b',reads ψ ((L:ℝ)⁻¹ • y))
  have hfg : ∀ y ∈ cb x, Tendsto (fun n => f n (nearest (N n) y)) atTop (𝓝 (g y)) := by
    intro y hy
    simp only [f,point_shrink]
    exact hb.prodMk_nhds (reads_limit hφ (hm y hy) (tendsto_const_nhds.smul (snap_limit ht y))
      fun n => hm _ (snap_mem (hN n) hy))
  have hbound : ∀ᶠ n in atTop, ∀ y ∈ cb x, ‖f n (nearest (N n) y)‖ ≤ max (‖b'‖+1) R := by
    filter_upwards [hR,hb.norm.eventually_le_const (lt_add_one ‖b'‖)] with n h₁ h₂ y hy
    simp only [f,Prod.norm_def,point_shrink]
    exact max_le_max h₂ (reads_bound h₁ (hm _ (snap_mem (hN n) hy)))
  simpa only [mixedPoly,f,g,reads,extractionValue] using
    block_compact hN x f g hfg hbound (mixedPoly_cont L d)

include ho in
theorem extractR_limit (d : ℝ) (W : Finset Blk)
    {N : ι → ℕ} (hN : ∀ i, Odd (N i)) (ht : Tendsto N l atTop)
    {φ : ι → Patch {a}} {ψ : Patch {a}} (hφ : Tendsto φ l (𝓝 ψ))
    {b : ι → Coefficients} {b' : Coefficients}
    (hb : ∀ X, IsPoly L 0 X → ∀ j, Tendsto (fun i => b i X j) l (𝓝 (b' X j))) :
    Tendsto (fun i => meshExtractR (N i) L d W (b i) (φ i)) l (𝓝 (localExtractR L d W b' ψ)) := by
  refine tendsto_finsetSum _ fun X hX => tendsto_finsetSum _ fun x hx => ?_
  have h : Tendsto (fun i => b i X) l (𝓝 (b' X)) :=
    tendsto_pi_nhds.mpr (hb X (Finset.mem_filter.mp hX).2.1)
  refine extend_odd hN ht (hφ.prodMk_nhds h)
    (fun n p => (∑ z ∈ sites n x.pos, extractionValue n L d p.2 p.1 z) / (n:ℂ)^3) _ ?_
  intro N' ho' ht' f hf
  exact mixed_seq ho d (Finset.mem_filter.mp hx).2 ho' ht' hf.fst_nhds hf.snd_nhds

include hn he ho in
private lemma rows_bounded (hw : W.card ≤ 8) (hi : ∀ x ∈ W, x.lev = a.lev) :
    ∃ C : ℕ → ℝ, ∀ k j z, ‖rowIntegral (L^k*L) a.lev (added F s L k j) W z‖ ≤ C j := by
  obtain ⟨B,hB,H⟩ := low_estimates hn
  have h (k z) := (H s he L (by exact_mod_cast ho.pos) k z).1
  exact ⟨BMS.Order.Readout.sectionCost L B,fun k => section_bound he ho k hB
    (h k) (h (k+1)) hw hi⟩

include hn he ho hl in
theorem qVacuum_limit (hw : W.card ≤ 8) (hi : ∀ x ∈ W, x.lev = a.lev)
    {k : ι → ℕ} (ht : Tendsto k l atTop) {g : ι → ℂ} {g' : ℂ} (hg : Tendsto g l (𝓝 g')) :
    Tendsto (fun i => qVacuum (L^(k i)*L) (added F s L (k i)) (g i) W a) l
      (𝓝 (12*g'^2*(∫ x in cb a,
        covarianceSection L ((3-2*s)/2) (continuumCov F s) 4 W x : ℝ))) := by
  obtain ⟨C,hC⟩ := rows_bounded hn he ho hw hi
  have H := block_compact (N := fun n => L^n*L) (fun _ => ho.pow.mul ho) a
    (fun n => rowIntegral (L^n*L) a.lev (added F s L n 4) W)
    (covarianceSection L ((3-2*s)/2) (continuumCov F s) 4 W)
    (fun x _ => row_limit hn he ho hl hi 4 x)
    (C := C 4) (Eventually.of_forall fun n _ _ => hC n 4 _) Complex.continuous_ofReal
  rw [integral_complex_ofReal] at H
  refine (((hg.pow 2).const_mul 12).mul (H.comp ht)).congr fun i => ?_
  rw [qVacuum,← Finset.mul_sum,mul_div_assoc]
  rfl

private def qPolynomial (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  let t := (p.1:ℂ)
  let c := (p.2.1:ℂ)
  36 * (p.2.2.1:ℂ) * (t^4 - 6*c*t^2 + 3*c^2) +
    48 * (p.2.2.2.1:ℂ) * (t^2-c) + 12 * (p.2.2.2.2:ℂ)

private lemma q_average (M : ℕ) (v : ℕ → Site → ℝ) (g : ℂ) (c : ℝ) (W : Finset Blk)
    (φ : Patch {a}) :
    meshExtractQ M v g c W φ = g^2 * ((∑ z ∈ sites M a.pos,
      qPolynomial (blockValue φ (point M z).ofLp,c,rowIntegral M a.lev (v 2) W z,
        rowIntegral M a.lev (v 3) W z,rowIntegral M a.lev (v 4) W z)) / (M:ℂ)^3) := by
  rw [meshExtractQ,qVacuum,← add_div,← Finset.sum_add_distrib,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold qPolynomial onsite wick4 wick2
  push_cast
  ring

include hn he ho hl in
private lemma extractQ_seq (hw : W.card ≤ 8) (hi : ∀ x ∈ W, x.lev = a.lev)
    {k : ℕ → ℕ} (ht : Tendsto k atTop atTop)
    {φ : ℕ → Patch {a}} {ψ : Patch {a}} (hφ : Tendsto φ atTop (𝓝 ψ))
    {g : ℕ → ℂ} {g' : ℂ} (hg : Tendsto g atTop (𝓝 g'))
    {c : ℕ → ℝ} {c' : ℝ} (hc : Tendsto c atTop (𝓝 c')) :
    Tendsto (fun n => meshExtractQ (L^(k n)*L) (added F s L (k n)) (g n) (c n) W (φ n)) atTop
      (𝓝 (g'^2 * ∫ x in cb a, qPolynomial (blockValue ψ x,c',
        covarianceSection L ((3-2*s)/2) (continuumCov F s) 2 W x,
        covarianceSection L ((3-2*s)/2) (continuumCov F s) 3 W x,
        covarianceSection L ((3-2*s)/2) (continuumCov F s) 4 W x))) := by
  obtain ⟨C,hC⟩ := rows_bounded hn he ho hw hi
  obtain ⟨R,_,hR⟩ := direction_bounded hφ
  let N (n) := L^(k n)*L
  have hN (n) : Odd (N n) := ho.pow.mul ho
  have hNt : Tendsto N atTop atTop := by
    simp only [N,← pow_succ]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hl : 1 < L)).comp
      ((tendsto_add_atTop_nat 1).comp ht)
  let r (n j) := rowIntegral (N n) a.lev (added F s L (k n) j) W
  let b := covarianceSection L ((3-2*s)/2) (continuumCov F s)
  let f := fun n z => (blockValue (φ n) (point (N n) z).ofLp,c n,r n 2 z,r n 3 z,r n 4 z)
  let f' := fun x => (blockValue ψ x,c',b 2 W x,b 3 W x,b 4 W x)
  have hp : Continuous qPolynomial := by unfold qPolynomial; fun_prop
  simp_rw [q_average]
  refine (hg.pow 2).mul (block_compact hN a f f' ?_
    (C := max R (max (‖c'‖+1) (max (C 2) (max (C 3) (C 4))))) ?_ hp)
  · intro x hx
    have hv := (reads_limit hφ hx (snap_limit hNt x) fun n => snap_mem (hN n) hx).fst_nhds
    have hr (j) := (row_limit hn he ho hl hi j x).comp ht
    exact hv.prodMk_nhds (hc.prodMk_nhds ((hr 2).prodMk_nhds ((hr 3).prodMk_nhds (hr 4))))
  · filter_upwards [hR,hc.norm.eventually_le_const (by linarith : ‖c'‖ < ‖c'‖+1)]
      with n h₁ h₂ x hx
    simp only [f,Prod.norm_def]
    have hv := (norm_fst_le (reads (φ n) (snap (N n) x))).trans
      (reads_bound h₁ (snap_mem (hN n) hx))
    exact max_le_max hv (max_le_max h₂ (max_le_max (hC _ 2 _) (max_le_max (hC _ 3 _) (hC _ 4 _))))

include hn he ho hl in
theorem extractQ_limit (hw : W.card ≤ 8) (hi : ∀ x ∈ W, x.lev = a.lev)
    {k : ι → ℕ} (ht : Tendsto k l atTop)
    {φ : ι → Patch {a}} {ψ : Patch {a}} (hφ : Tendsto φ l (𝓝 ψ))
    {g : ι → ℂ} {g' : ℂ} (hg : Tendsto g l (𝓝 g'))
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 ((continuumCov F s).Cp 0))) :
    Tendsto (fun i => meshExtractQ (L^(k i)*L) (added F s L (k i)) (g i) (c i) W (φ i)) l
      (𝓝 (extractQ L ((3-2*s)/2) (continuumCov F s) g' W ψ)) := by
  refine extend_seq ht (hφ.prodMk_nhds (hg.prodMk_nhds hc))
    (fun n p => meshExtractQ (L^n*L) (added F s L n) p.2.1 p.2.2 W p.1) _ ?_
  intro N hN f hf
  exact extractQ_seq hn he ho hl hw hi hN hf.fst_nhds hf.snd_nhds.fst_nhds hf.snd_nhds.snd_nhds

end
end ConformalQFT.Lattice.Mesh
