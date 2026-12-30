import ConformalQFT.TwistedMarch

/-! The same scalar is read at any remaining period. Summing the
increments after step i costs the tail of a convergent positive series. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities Local Carries Supported At reg regionAt down)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  Volume.lifted FSp.clos JetMass forward seed transfer

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ}
    {q : ℕ} [NeZero q] {hq : Odd q} {D : Finset Blk} {j : Sm → ℝ}
    {ψ : ℕ → Sm} {T A M b R : ℝ} {k N : ℕ}

lemma telescope (hL : 65536 ≤ S.L) (he : S.ε ∈ Ioc (0:ℝ) (1/5)) (hsize : 29 ≤ q)
    (ht : 0 < T) (hA : 0 ≤ A) (hb : 0 < b) (hR : 0 < R)
    (hd : IsPoly S.L 0 D) (hj : Atomic D j M)
    (h₀ : JetMass S.L (S.stage g k).h (2*S.κ)
      (seed hs S g m k (side_odd hq S.odd N) D (ψ (side q S.L N))) b)
    (hp : StepBound hs S g m T A M) (hh : ∀ k, 0 < (S.stage g k).h)
    (hz : GasIdentity hs S g m) (hw : ValueIdentity hs S g m) (hf : FinalBound hs S g m hq M R)
    {r : ℂ} (hr : readAt hs S hq g m k D j ψ 0 N r)
    (i n : ℕ) (hi : i+n=N) :
    let p := march hs S g m k D j ψ i (side_odd hq S.odd n)
    let P := major S.L D T A M b
    ‖r-p.1‖ ≤ R * ((P N).2 + (P N).1 * massAt M N) + (P N).1 - (P i).1 := by
  let P := major S.L D T A M b
  let c := fun i l => (march hs S g m k D j ψ i (side_odd hq S.odd l)).1
  have hpos (i) : 0 ≤ (P i).1 ∧ 0 < (P i).2 := major_pos S.odd.pos ht hA hj.nonneg hb i
  have hest := march_estimate hs (hq := hq) hL he hsize ht hA hb hd hj h₀ hp
  have hend := read_end hs S hq g m N hr (by
    intro t l hit h
    have ha := hsize.trans (side_big S.odd l)
    refine read_next hs S hq g m h (hz _ _ ha) ?_
    intro φ hφ
    obtain ⟨hl,_,_,ht',_⟩ := hest t (l+1) hit
    exact hw _ _ ha φ hφ (region_poly S.odd hd t) (source_at hj S.odd hL he t) _
      (march_carries hs S g m k _ D j ψ t) (control ht' S.odd.pos (hh _).le hl))
  obtain ⟨hl,_,hc,ht',_⟩ := hest N 0 (Nat.add_zero _)
  have hm := mass_nn hj.nonneg N
  have hfin : ‖r-c N 0‖ ≤ R * ((P N).2 + (P N).1 * massAt M N) := by
    have h := hf (k+N) (P N).2 (hpos N).2.le _ (size ht' S.odd.pos (hh _).le hl)
      (massAt M N) ⟨hm,mass_le hj.nonneg N⟩ (source_at hj S.odd hL he N) r hend
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hm)) hR.le)
  have htail : ‖c N 0 - c i n‖ ≤ (P N).1 - (P i).1 := by
    induction n generalizing i with
    | zero =>
      rw [Nat.add_zero] at hi
      rw [hi,sub_self,sub_self,norm_zero]
    | succ n ih =>
      have hu : ‖c (i+1) n - c i (n+1)‖ ≤ (P i).2 := (hest i (n+1) hi).2.2.2.2 n rfl
      refine (norm_sub_le_norm_sub_add_norm_sub _ (c (i+1) n) _).trans
        ((add_le_add (ih (i+1) (by omega)) hu).trans_eq ?_)
      change (P N).1 - ((P i).1 + (P i).2) + (P i).2 = _
      ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (c N 0) _).trans ((add_le_add hfin htail).trans_eq (by ring))

lemma numerical_tail {L : ℕ} (ho : Odd L) (hl : 3 ≤ L) (hd : IsPoly L 0 D)
    (ht : 0 < T) (ha : 0 ≤ A) (hm : 0 ≤ M) (hb : 0 < b) (R : ℝ) :
    let P := major L D T A M b
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop,
      R * ((P (i+n)).2 + (P (i+n)).1 * massAt M (i+n)) + (P (i+n)).1 - (P i).1 ≤ E i := by
  intro P
  have h := summable_major ho hl hd ht ha hm hb
  let v := ∑' i, (P i).2
  have hc : Tendsto (fun i => (P i).1) atTop (𝓝 v) :=
    h.hasSum.tendsto_sum_nat.congr fun i => (major_sum ..).symm
  have hd' : Tendsto (fun i => (P i).2) atTop (𝓝 0) := h.tendsto_atTop_zero
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hm' : Tendsto (massAt M) atTop (𝓝 0) := by
    unfold massAt; simpa only [zero_mul] using h₂.mul_const M
  have hlim := ((hd'.add (hc.mul hm')).const_mul R).add hc
  rw [mul_zero,add_zero,mul_zero,zero_add] at hlim
  refine ⟨fun i => v-(P i).1+(1/2:ℝ)^i,?_,fun i => ?_⟩
  · simpa only [sub_self,zero_add] using ((tendsto_const_nhds (x := v)).sub hc).add h₂
  have hi : Tendsto (fun n => i+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id
  exact ((hlim.sub_const (P i).1).comp hi).eventually_le_const
    (lt_add_of_pos_right _ (by positivity : (0:ℝ) < (1/2:ℝ)^i))

theorem comparison_of_bounds (hL : 65536 ≤ S.L) (he : S.ε ∈ Ioc (0:ℝ) (1/5))
    (hsize : 29 ≤ q) (hk : 0 < S.κ)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hv : C S 0 0 = variance (power S.ε)) (hg : 0 < g)
    (hh : ∀ k, 0 < (S.stage g k).h)
    (hz : GasIdentity hs S g m) (hw : ValueIdentity hs S g m) (hu : SeedBound hs S g m)
    (hstep : ∀ M ≥ (0:ℝ), ∃ T > (0:ℝ), ∃ A ≥ (0:ℝ), StepBound hs S g m T A M)
    (hlast : ∀ M ≥ (0:ℝ), ∃ R > (0:ℝ), FinalBound hs S g m hq M R) :
    Comparison hs S hq g m := by
  refine ⟨fun k _ _ ha hb => early_gas hs hc hv hg hz k ha hb,?_⟩
  intro D hD M hM C hC
  obtain ⟨T,ht,A,hA,hp⟩ := hstep M hM
  obtain ⟨R,hR,hf⟩ := hlast M hM
  let b := C*price S.L D.card
  have hb : 0 < b := mul_pos hC (price_pos S.odd.pos _)
  let P := major S.L D T A M b
  obtain ⟨E,hE,hE'⟩ := numerical_tail S.odd (by omega) hD ht hA hM hb R
  refine ⟨E,hE,fun i => ⟨(P i).2,(major_pos S.odd.pos ht hA hM hb i).2.le,?_⟩⟩
  have hside : Tendsto (fun n => side q S.L (i+n)) atTop atTop := by
    have hi : Tendsto (fun n => i+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id
    refine tendsto_atTop_mono (fun n => ?_) ((tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < S.L by omega)).comp hi)
    rw [side_eq]
    exact Nat.le_mul_of_pos_left _ hq.pos
  filter_upwards [hE' i,hside.eventually (seed_zero_cost hD.2 hk.le)] with n hn hx
  intro k j hj H hH hcost ha p ha'
  let a := side q S.L (i+n)
  obtain ⟨hoff,hreg⟩ := hx H hH
  rw [← wrapped_eq hH] at hoff hreg
  have hφ : twistedField a (wrapped hH a) := by rw [wrapped_eq]; exact signedWrap_twisted a _
  have h₀ := hu k ha' (hsize.trans (side_big S.odd _)) D _ hφ C (fun X => (hreg X).trans hcost)
  obtain ⟨hl,_,_,ht',_⟩ := march_estimate hs hL he hsize ht hA hb hD hj
    (hq := hq) (N := i+n) (ψ := wrapped hH) h₀ hp i n rfl
  refine ⟨size ht' S.odd.pos (hh _).le hl,fun r hr => ?_⟩
  have hr' := read_start hs S hq g m (ψ := wrapped hH) (torus_local S g m k hs ha') hoff hr
  exact (telescope hs (hq := hq) hL he hsize ht hA hb hR hD hj h₀ hp hh hz hw hf hr' i n rfl).trans hn

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
