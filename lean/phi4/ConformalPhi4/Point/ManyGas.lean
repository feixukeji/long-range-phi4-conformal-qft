import ConformalPhi4.Point.ManyRoute

/-! 任意多个根的气体行列。逐个开洞，终端只付每个标记的加权绝对和。 -/
open Finset MeasureTheory
namespace ConformalPhi4.Point.Labels
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Reblock Ins Classical Volume
set_option maxHeartbeats 1800000
variable {ι τ R : Type} [DecidableEq ι] [CommRing R]
  {s : Finset ι} {i : ι} {T : τ → τ → Prop}

def holes (T : τ → τ → Prop) (Λ : Finset τ) (v : τ → R)
    (K : Finset τ → R) (w : ι → Finset τ → R) (s : Finset ι) (Y : Finset τ) :=
  Labels.mixed (fun L => gOut T Λ v L Y) K w s

lemma holes_empty (Λ : Finset τ) (v : τ → R) (K : Finset τ → R) (w : ι → Finset τ → R)
    (s : Finset ι) :
    holes T Λ v K w s ∅ = Labels.mixed (gasOn T Λ v) K w s := by
  have he (L : Finset τ → R) : gOut T Λ v L ∅ = gasOn T Λ v L := by
    rw [gOut,filter_true_of_mem (fun A _ Z _ x hx => (notMem_empty x hx).elim),gasOn]
    simp only [empty_union]
  unfold holes
  simp_rw [he]

theorem holes_step (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i) (Λ Y : Finset τ)
    (v : τ → R) (K : Finset τ → R) (w : ι → Finset τ → R)
    {b : τ} (hb : At b (w i)) (hi : i ∉ s) :
    holes T Λ v K w (insert i s) Y =
      ∑ X ∈ Λ.powerset.filter (Apart T Y), w i X * holes T Λ v K w s (Y ∪ X) := by
  rw [holes,mixed_insert _ _ _ hi]
  simp only [hole_add hr hs _ _ _ _ hb,add_sub_cancel_left,Point.Labels.coeff,
    smul_sum,holes,Point.Labels.mixed,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => sum_congr rfl fun t _ => ?_
  simp only [zsmul_eq_mul]
  rw [mul_left_comm]

def bill (p : Finset τ → ℂ) [Fintype τ] := ∑ X, ‖p X‖ * 2^X.card

theorem holes_bound [Fintype τ] (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
    (v : τ → ℂ) (K : Finset τ → ℂ) (w : ι → Finset τ → ℂ)
    (h : ∀ i ∈ s, ∃ b, At b (w i)) {Z : ℂ}
    (hb : ∀ Y, ‖gOut T univ v K Y / Z‖ ≤ 2^Y.card) (Y : Finset τ) :
    ‖holes T univ v K w s Y / Z‖ ≤ 2^Y.card * ∏ i ∈ s, bill (w i) := by
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    simp only [holes,Point.Labels.mixed,coeff_empty,corners,sum_empty,add_zero,
      prod_empty,mul_one]
    exact hb Y
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := h i (mem_insert_self ..)
    have ht := ih (fun j hj => h _ (mem_insert_of_mem hj))
    rw [holes_step hr hs _ _ _ _ _ hb hi,Finset.sum_div,prod_insert hi,bill,sum_mul,mul_sum,
      powerset_univ]
    refine (norm_sum_le _ _).trans ?_
    have hnn : 0 ≤ ∏ j ∈ s, bill (w j) :=
      prod_nonneg fun j _ => sum_nonneg fun _ _ => by positivity
    refine le_trans (b := ∑ X ∈ univ.filter (Apart T Y),
      2^Y.card * (‖w i X‖ * 2^X.card * ∏ j ∈ s, bill (w j))) (sum_le_sum fun X _ => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
    rw [mul_div_assoc,norm_mul]
    have hc : (2:ℝ)^(Y ∪ X).card ≤ 2^Y.card * 2^X.card := by
      rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (card_union_le ..)
    refine (mul_le_mul_of_nonneg_left (ht (Y ∪ X)) (norm_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hnn)
      (norm_nonneg _)).trans_eq (by ring)

end
end ConformalPhi4.Point.Labels

namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Point.Labels
set_option maxHeartbeats 2100000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {q k : ℕ}

def manyPayoff (A : D.Dynamics P ε) (g m : ℝ) (q k n : ℕ)
    (w : ι → Activities (sideAt P.L q k)) (s : Finset ι) :=
  manyRun A g m q k n w s / vacAll A g m q n k

theorem manyPayoff_step (h : A.Critical g m)
    (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
    (hq : 29 ≤ q+3) (k n : ℕ) {w : ι → Activities (sideAt P.L q (k+1))}
    (hw : Usable (2*P.κ) w s) :
    let a := sideAt P.L q k
    manyPayoff A g m q (k+1) n w s =
      manyPayoff A g m q k (n+1) (fun i => torusOne a A g m n 0 (w i)) s +
       ∑ Q ∈ (parts s).erase (singles s),
         manyPayoff A g m q k (n+1) (torusGroup a A g m n w) Q := by
  intro a
  have hn : vacuum a A g m n ≠ 0 := Slice.total_ne _
  unfold manyPayoff
  rw [manyRun_step h H he hq k n hw,vacAll,mul_div_mul_left _ _ hn,add_div,Finset.sum_div]

theorem manyPayoff_end (room : TerminalRoom A) (h : A.Critical g m)
    (hq : 29 ≤ q+3) (n : ℕ) {w : ι → Activities (q+3)}
    (hw : Usable (2*P.κ) w s) :
    ‖manyPayoff A g m q 0 n w s‖ ≤ ∏ i ∈ s, bill (atField (w i) 0) := by
  let Z₀ := density₀ (q+3) A g m n 0
  let v := siteWeight (q+3) A g m n 0
  let K := atField (torusK A g m n (q+3)) 0
  let u := fun i => atField (w i) 0
  have ha (i) (hi : i ∈ s) : ∃ x, At x (u i) := by
    obtain ⟨x,hx⟩ := (hw i hi).2
    exact ⟨x,fun X hn => by rw [show u i X = w i X 0 from rfl,hx X hn]; rfl⟩
  have hb (Y) : ‖Ins.gOut Adj univ v K Y / Z₀‖ ≤ 2^Y.card := by
    have ht := norm_terminal room h n hq Y
    rw [terminal_eq h n] at ht
    exact ht
  have hu := holes_bound adj_refl (fun _ _ => adj_symm) v K u ha hb ∅
  rw [holes_empty,card_empty,pow_zero,one_mul] at hu
  exact hu

end
end ConformalPhi4.Volume
