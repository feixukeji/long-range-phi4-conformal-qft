import ConformalQFT.RadialGapMany

/-! An exponential bound for the remaining steps after a first merger.
Only that first merger has to retain a separation factor. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Point.Labels Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ}
    {ι : Type} [DecidableEq ι] {s : Finset ι} {p : ι → Packet A}
    {a : ι → ℝ} {Q : Finset (Finset ι)} {t : ℝ}

def fee (U : PairPlan P) (C : ℝ) (r : ℕ) :=
  1 + 2*|C| + ∑ i ∈ range (r+1), mergeCost U i

def count (r : ℕ) := ((2^(2^r) : ℕ):ℝ)

def crude (U : PairPlan P) (C : ℝ) (r : ℕ) := (1+count r) * (fee U C r)^r

lemma fee_bounds (U : PairPlan P) (C : ℝ) (r : ℕ) :
    1 ≤ fee U C r ∧ 2*C ≤ fee U C r ∧ ∀ i ≤ r, mergeCost U i ≤ fee U C r := by
  have hp (i : ℕ) (_ : i ∈ range (r+1)) := (mergeCost_pos U i).le
  have h := sum_nonneg hp
  unfold fee
  refine ⟨by linarith [abs_nonneg C],by linarith [le_abs_self C],fun i hi => ?_⟩
  exact (single_le_sum hp (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
    (le_add_of_nonneg_left (by positivity))

lemma crude_pos (U : PairPlan P) (C : ℝ) (r : ℕ) : 0 < crude U C r := by
  have := zero_lt_one.trans_le (fee_bounds U C r).1
  unfold crude count
  positivity

lemma part_ne (hs : s.Nonempty) (hq : Q ∈ parts s) : Q.Nonempty := by
  obtain ⟨i,hi⟩ := hs
  rw [← covers hq,labels,mem_biUnion] at hi
  obtain ⟨e,he,_⟩ := hi
  exact ⟨_,he⟩

variable [NeZero P.L]

lemma partition_packets (d : Limit.PointCase F U ν) (n : ℕ) (hq : Q ∈ parts s)
    (hne : Q ≠ singles s) (hs : s.card ≤ r)
    (hp : ∀ i ∈ s, AtCenter P (l+1) (p i).site)
    (hr : ∀ i ∈ s, (p i).IsReal)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, Anchored.size (p i).value ≤ a i)
    (ht : 0 < t) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (2:ℝ)^(-Point.separation (parentMark P.L (p i).site) (parentMark P.L (p j).site)/2) ≤ t) :
    ∃ (z : Finset ι → Packet A) (b : Finset ι → ℝ), (∀ e ∈ Q, AtCenter P l (z e).site) ∧
      (∀ e ∈ Q, (z e).IsReal) ∧ (∀ e ∈ Q, 0 < b e) ∧
      (∀ e ∈ Q, Anchored.size (z e).value ≤ b e) ∧
      (∀ e ∈ Q, (z e).seq = seqGroup A g m n (fun i => (p i).seq) e) ∧
      (∏ e ∈ Q, b e) ≤ t * (fee U C r ^ r * ∏ i ∈ s, a i) := by
  obtain ⟨e₀,he₀,hc₀⟩ := Point.joined_piece hq hne
  obtain ⟨i₀,hi₀,j₀,hj₀,hne₀⟩ := one_lt_card.mp hc₀
  let : Nonempty (Packet A) := ⟨p i₀⟩
  let b (e : Finset ι) := (if e = e₀ then t else 1) * (fee U C r * ∏ i ∈ e, a i)
  have he (e) (he : e ∈ Q) : ∃ z : Packet A, AtCenter P l z.site ∧ z.IsReal ∧
      Anchored.size z.value ≤ b e ∧ z.seq = seqGroup A g m n (fun i => (p i).seq) e := by
    obtain ⟨⟨u,hu⟩,hsub⟩ := piece_subset hq he
    have hv (i j : ι) (hi : i ∈ e) (hj : j ∈ e)
        (h : (2:ℝ)^(-Point.separation (parentMark P.L (p i).site) (parentMark P.L (p j).site)/2)
          ≤ if e = e₀ then t else 1) :
        ∃ z : Packet A, AtCenter P l z.site ∧ z.IsReal ∧ Anchored.size z.value ≤ b e ∧
          z.seq = seqGroup A g m n (fun i => (p i).seq) e := by
      obtain ⟨z,hz,heq,hre,hc⟩ := group_packet d.ctx.ready F.critical d.ready.1 d.ready.2.2.1
        n p (a := a) (fun i h => hr i (hsub h)) (fun i h => hb i (hsub h))
        (fun i h => ha i (hsub h)) hu hi hj (Point.sep_cover ..)
      refine ⟨z,hz.symm ▸ (hp u (hsub hu)).next,hre,hc.size_le.trans ?_,heq⟩
      have h₀ := prod_nonneg (s := e) (f := a) (fun i hi => (ha i (hsub hi)).le)
      exact mul_le_mul h (mul_le_mul_of_nonneg_right
        ((fee_bounds U C r).2.2 _ ((card_le_card hsub).trans hs)) h₀)
        (mul_nonneg (mergeCost_pos ..).le h₀) (by split <;> positivity)
    by_cases hh : e = e₀
    · subst e
      exact hv _ _ hi₀ hj₀ (by rw [if_pos rfl]; exact hd _ (hsub hi₀) _ (hsub hj₀) hne₀)
    exact hv u u hu hu (by
      rw [if_neg hh]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Point.sep_nn ..)) zero_le_two))
  choose! z hz using he
  have hf := (fee_bounds U C r).1
  refine ⟨z,b,fun _ h => (hz _ h).1,fun _ h => (hz _ h).2.1,fun e h => ?_,
    fun _ h => (hz _ h).2.2.1,fun _ h => (hz _ h).2.2.2,?_⟩
  · exact mul_pos (by split <;> positivity) (mul_pos (zero_lt_one.trans_le hf)
      (prod_pos fun _ hi => ha _ ((piece_subset hq h).2 hi)))
  unfold b
  rw [prod_mul_distrib,prod_ite_eq' _ e₀,if_pos he₀,prod_mul_distrib,prod_const,
    product_of_parts hq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hf ((fewer hq hne).le.trans hs))
    (prod_nonneg fun _ h => (ha _ h).le)) ht.le

lemma crude_bound (d : Limit.PointCase F U ν) (n l k : ℕ) (hs : s.Nonempty) (hc : s.card ≤ r)
    (hp : ∀ i ∈ s, AtCenter P l (p i).site) (hr : ∀ i ∈ s, (p i).IsReal)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, Anchored.size (p i).value ≤ a i) :
    Carried F n l k (many A g m n s (fun i => (p i).seq)) (crude U C r ^ l * ∏ i ∈ s, a i) := by
  induction l generalizing ι n with
  | zero =>
    rw [pow_zero,one_mul]
    exact many_end d _ _ hs hp hr ha hb
  | succ l ih =>
    let J := crude U C r
    let H := fee U C r
    let K := J^l * (H^r * ∏ i ∈ s, a i)
    have hJ : 0 < J := crude_pos ..
    have hH : 1 ≤ H := (fee_bounds ..).1
    have ht := prod_pos ha
    have hK : 0 < K := by unfold K; positivity
    have h₁ : Carried F (n+1) l k
        (many A g m (n+1) s (fun i => seqOne A g m n 0 (p i).seq)) K := by
      let : Nonempty (Packet A) := ⟨p hs.choose⟩
      choose! z hz using fun i hi => packet_free d.ctx d.ready.1 d.ready.2.2.1 n (p i) (hr i hi)
      have h := ih (s := s) (n := n+1) (p := z) (a := fun i => H*a i) hs hc
        (fun i hi => by rw [(hz i hi).1]; exact (hp _ hi).next)
        (fun i hi => (hz i hi).2.2.1) (fun i hi => mul_pos (zero_lt_one.trans_le hH) (ha _ hi))
        (fun i hi => (hz i hi).2.2.2.size_le.trans (mul_le_mul (fee_bounds U C r).2.1
          (hb i hi) (apply_nonneg _ _) (zero_le_one.trans hH)))
      rw [many_eq A g m _ (v := fun i => seqOne A g m n 0 (p i).seq)
        (fun i hi => (hz i hi).2.1),prod_mul_distrib,prod_const] at h
      exact h.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hH hc) ht.le) (pow_nonneg hJ.le _))
    have h₂ (Q) (hQ : Q ∈ (parts s).erase (singles s)) :
        Carried F (n+1) l k (many A g m (n+1) Q
          (seqGroup A g m n (fun i => (p i).seq))) K := by
      obtain ⟨hn,hq⟩ := mem_erase.mp hQ
      obtain ⟨z,b,hz,hre,hb',hz',he,hc'⟩ := partition_packets d n hq hn hc hp hr ha hb
        zero_lt_one (fun _ _ _ _ _ => Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Point.sep_nn ..)) zero_le_two))
      rw [← many_eq A g m _ he]
      rw [one_mul] at hc'
      exact (ih (n := n+1) (part_ne hs hq) ((fewer hq hn).le.trans hc) hz hre hb' hz').mono
        (mul_le_mul_of_nonneg_left hc' (pow_nonneg hJ.le _))
    refine (advance_many d (fun i _ => (p i).before.admitted) h₁ h₂).mono ?_
    rw [sum_const,nsmul_eq_mul,pow_succ]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Point.count_parts hc)) hK.le)).trans_eq ?_
    unfold K J H crude count
    ring

end
end ConformalQFT.Radial.Mark
