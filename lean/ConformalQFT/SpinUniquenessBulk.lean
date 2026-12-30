import ConformalQFT.SpinUniquenessBlocks

/-! Passing the diagonal inequality to infinite volume. The good
translate may depend on both the field and the outer volume. The margin
condition suffices for convergence of all its local moments. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology SpinCompact SpinStates
noncomputable section
set_option maxHeartbeats 1800000
variable {s g m h C d t : ℝ} {π ρ : State} {D : Finset Site}

lemma volume_all (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π) : AllInt π := by
  have := hp.1
  obtain ⟨C,_,hc⟩ := volume_exp hs hg m h 1
  exact exp_all (hc h ⟨hh,le_rfl⟩ _ hp)

lemma plus_all (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π) : AllInt π := by
  have := hp.choose_spec.2.1
  obtain ⟨C,_,hc⟩ := plus_exp hs hg hp 1
  exact exp_all hc

lemma finite_le_volume (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π)
    (E : Finset Site) {k : ℕ} (x : Fin k → Site) :
    (∫ σ, monomial x σ ∂finiteLaw s g m h E) ≤ ∫ σ, monomial x σ ∂π := by
  refine ge_of_tendsto (volume_moment hs hg hh hp x) ?_
  exact (eventually_subset E).mono fun _ hE => finite_mono hs hg hh le_rfl hE _ _

lemma shifted_moments (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π)
    (E : ℕ → Finset Site) (a : ℕ → Site) (ha : ∀ n, (cube n).image (· + a n) ⊆ E n)
    (k : ℕ) (x : Fin k → Site) :
    Tendsto (fun n => ∫ σ, monomial (fun i => x i + a n) σ ∂finiteLaw s g m h (E n))
      atTop (𝓝 (∫ σ, monomial x σ ∂π)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (volume_moment hs hg hh hp x)
    tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · rw [← finite_translate hs hg hh (cube n) (a n)]
    exact finite_mono hs hg hh le_rfl (ha n) _ _
  · refine (finite_le_volume hs hg hh hp (E n) (fun i => x i + a n)).trans_eq ?_
    have ht := volume_stationary hs hg hh hp (a n)
    have he := integral_map (μ := π) ht.measurable.aemeasurable
      (monomial_continuous x).aestronglyMeasurable
    rw [ht.map_eq] at he
    exact he.symm

variable {ι I : Type} [Fintype I] {l : Filter ι} {μ : ι → State} {a : ι → Site}
  {x : I → Site}

lemma tendsto_block (hi : AllInt π) (hi' : ∀ᶠ n in l, AllInt (μ n))
    (ha : ∀ (k : ℕ) (y : Fin k → Site),
      Tendsto (fun n => ∫ σ, monomial (fun i => y i + a n) σ ∂μ n)
        l (𝓝 (∫ σ, monomial y σ ∂π))) (x : I → Site) :
    Tendsto (fun n => first (μ n) (fun i => x i + a n)) l (𝓝 (first π x)) ∧
      Tendsto (fun n => second (μ n) (fun i => x i + a n)) l (𝓝 (second π x)) := by
  constructor
  · rw [first_eq hi]
    have ht (i : I) := ha 2 (fun _ => x i)
    simp only [monomial, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ht
    refine ((tendsto_finsetSum Finset.univ (fun i _ => ht i)).div_const _).congr' ?_
    exact hi'.mono fun n hn => (first_eq hn _).symm
  rw [second_eq hi]
  have ht (i j : I) : Tendsto (fun n => ∫ σ, sqPair (x i+a n) (x j+a n) σ ∂μ n)
      l (𝓝 (∫ σ, sqPair (x i) (x j) σ ∂π)) := by
    have hh := ha 4 ![x i,x i,x j,x j]
    simp only [monomial,Fin.prod_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero,
      Fin.prod_univ_zero,mul_one] at hh
    simpa only [sqPair,sq,mul_assoc] using hh
  refine ((tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => ht i j).div_const _).congr' ?_
  exact hi'.mono fun n hn => (second_eq hn _).symm

namespace Tangle
open scoped Classical

def lhs (π ρ : State) (x : I → Site) (d : ℝ) := 3*d^2 * diff π ρ x - 2*d^3
def fluct (π ρ : State) (x : I → Site) (d : ℝ) := spread π ρ x - 2*d*diff π ρ x + d^2

lemma limits {ν : ι → State}
    (h1 : Tendsto (fun n => first (μ n) (fun i => x i + a n)) l (𝓝 (first π x)) ∧
      Tendsto (fun n => second (μ n) (fun i => x i + a n)) l (𝓝 (second π x)))
    (h2 : Tendsto (fun n => first (ν n) (fun i => x i + a n)) l (𝓝 (first ρ x)) ∧
      Tendsto (fun n => second (ν n) (fun i => x i + a n)) l (𝓝 (second ρ x))) (d : ℝ) :
    Tendsto (fun n => lhs (μ n) (ν n) (fun i => x i + a n) d) l (𝓝 (lhs π ρ x d)) ∧
      Tendsto (fun n => fluct (μ n) (ν n) (fun i => x i + a n) d) l (𝓝 (fluct π ρ x d)) := by
  have hx := h1.1.sub h2.1
  have hy := (h1.2.sub ((h1.1.const_mul 2).mul h2.1)).add h2.2
  exact ⟨(hx.const_mul _).sub tendsto_const_nhds,(hy.sub (hx.const_mul _)).add tendsto_const_nhds⟩

lemma volume_gap (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : h ∈ Ioc (0:ℝ) 1)
    (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π) (hr : Free s g m ρ)
    (hc : 0 ≤ C) (hb : ∀ h ∈ Icc (0:ℝ) 1, ∀ E, ExpBound (finiteLaw s g m h E) 1 C)
    (hd : 0 ≤ d) (ht : 0 < t) (v : D)
    {p : ℕ} (hD : D ⊆ cube p) {L : ℝ} (ha : ∀ n, ∃ i : cube n,
      forkProb s hg m h (region (cube (extent p n)) D (center p i.val)) ≤ L) :
    lhs π ρ (fun i : D => i.val) d ≤ error (2000000*C) d t D.card +
      3/t * fluct π ρ (fun i : D => i.val) d + L/t^3 := by
  choose i hi using ha
  let E (n : ℕ) := cube (extent p n)
  let a (n : ℕ) := center p (i n).val
  let x (j : D) := j.val
  have hm (n) : (cube n).image (· + a n) ⊆ E n := margin p (i n)
  have h1 := tendsto_block (volume_all hs hg hh.1.le hp)
    (Eventually.of_forall fun n => finite_all hs hg m h (E n)) (shifted_moments hs hg hh.1.le hp E a hm) x
  have h2 := tendsto_block (volume_all hs hg le_rfl hr)
    (Eventually.of_forall fun n => finite_all hs hg m 0 (E n)) (shifted_moments hs hg le_rfl hr E a hm) x
  obtain ⟨hl,hu⟩ := limits h1 h2 d
  refine le_of_tendsto_of_tendsto hl ((tendsto_const_nhds.add (hu.const_mul (3/t))).add
    tendsto_const_nhds) (Eventually.of_forall fun n => ?_)
  let B := region (E n) D (a n)
  let l := placeEquiv D (E n) (a n) (Uniqueness.block_mem hD (i n))
  have hcB : Fintype.card B = D.card :=
    (Fintype.card_congr l.symm).trans (Fintype.card_coe _)
  have hn : 1 ≤ Fintype.card B := hcB.ge.trans' (Finset.card_pos.mpr ⟨_,v.property⟩)
  have hu' := scaled_bound hs hg hh.1.le hc (hb h ⟨hh.1.le,hh.2⟩ (E n))
    (hb 0 (by norm_num) (E n)) B hn hd ht
  obtain ⟨h3,h4⟩ := gap_formula hs hg m h (translated D (a n)) B l (fun _ => rfl)
  rw [h3,h4,hcB] at hu'
  exact hu'.trans (add_le_add_right (div_le_div_of_nonneg_right (hi n) (by positivity)) _)

lemma plus_gap (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π) (hr : Free s g m ρ)
    (hc : 0 ≤ C) (hb : ∀ h ∈ Icc (0:ℝ) 1, ∀ E, ExpBound (finiteLaw s g m h E) 1 C)
    (hd : 0 ≤ d) (ht : 0 < t) (v : D) :
    lhs π ρ (fun i : D => i.val) d ≤ error (2000000*C) d t D.card +
      3/t * fluct π ρ (fun i : D => i.val) d := by
  let x (i : D) := i.val
  have hi := plus_all hs hg hp
  obtain ⟨u,hu,hw⟩ := hp
  have hb' : ∀ᶠ h in 𝓝[>] (0:ℝ), ExpBound (u h) 1 C := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    exact limit_exp (hu h hh.1) (Eventually.of_forall fun n =>
      Griffiths.law_probability hs hg m h (cube n))
      (Eventually.of_forall fun n => hb h ⟨hh.1.le,hh.2⟩ (cube n))
  have hpr : ∀ᶠ h in 𝓝[>] (0:ℝ), IsProbabilityMeasure (u h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh using (hu h hh).1
  have hi' : ∀ᶠ h in 𝓝[>] (0:ℝ), AllInt (u h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh using volume_all hs hg (le_of_lt hh) (hu h hh)
  have hh := tendsto_block (a := fun _ => 0) hi hi' (fun k y => by
    simp only [add_zero]
    exact (limit_monomial hw hpr hb' y).2) x
  have hr' : Tendsto (fun _ : ℝ => first ρ (fun i => x i + 0)) (𝓝[>] (0:ℝ)) (𝓝 (first ρ x)) ∧
      Tendsto (fun _ : ℝ => second ρ (fun i => x i + 0)) (𝓝[>] (0:ℝ)) (𝓝 (second ρ x)) := by
    simp only [add_zero]
    exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  obtain ⟨hl,hf⟩ := limits (ν := fun _ => ρ) hh hr' d
  simp only [add_zero] at hl hf
  obtain ⟨p,hD⟩ := (eventually_subset D).exists
  let A := (D.card:ℝ) * incidentCost s C
  have ht' := (tendsto_const_div_atTop_nhds_zero_nat A).div_const (t^3)
  rw [zero_div] at ht'
  refine ge_of_tendsto (show Tendsto (fun M : ℕ => error (2000000*C) d t D.card +
      3/t * fluct π ρ x d + A/M/t^3) atTop
      (𝓝 (error (2000000*C) d t D.card + 3/t * fluct π ρ x d)) by
        simpa only [add_zero] using ht'.const_add (error (2000000*C) d t D.card + 3/t * fluct π ρ x d)) ?_
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop D.card] with M hm hM
  obtain ⟨L,_,hL⟩ := choose_block hs hg m hc D hD v M hm hM
  have hl' : Tendsto (fun h => L * h + A/M) (𝓝[>] (0:ℝ)) (𝓝 (A/M)) := by
    simpa only [mul_zero,zero_add,id_eq] using
      (((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul L).add_const
        (A/M))
  refine le_of_tendsto_of_tendsto hl (((hf.const_mul (3/t)).const_add
    (error (2000000*C) d t D.card)).add (hl'.div_const (t^3))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh'
  exact volume_gap hs hg hh' (hu h hh'.1) hr hc hb hd ht v hD (fun n =>
    hL h hh' n (hb h ⟨hh'.1.le,hh'.2⟩ _) (hb 0 (by norm_num) _))

end Tangle
end
end ConformalQFT.Lattice.Uniqueness
