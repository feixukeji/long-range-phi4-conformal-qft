import ConformalPhi4.Volume.JetTail

/-! Uniform directional bounds with a real decay exponent. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {X Y R : Finset Blk} {f : Sm} {d : ℝ} {k : ℕ}

def edgeCost (P : Plan N) (ε : ℝ) :=
  8/Real.log 2 * (vConstant P * ε + 6*endCost P ε)

lemma edge_nonneg (A : D.Dynamics P ε) : 0 ≤ edgeCost P ε := by
  have := vConstant_pos P
  have := A.S.small.range.1
  have := endCost_nonneg P ε
  have := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  unfold edgeCost; positivity

lemma weak_buffer (hL : 0 < P.L) (h : BlockGap X R (k+1:ℝ))
    {Λ : Finset Blk} (hl : Limit.Layer Λ) (hx : X ⊆ Λ) (hr : R ⊆ Λ) :
    Buffered (Tch P.L) Λ (Λ \ R) X k := by
  intro Z hZ
  apply bridge_length hL hl hx hr h Z
  obtain ⟨hm,ha,hb⟩ := mem_filter.mp hZ
  rw [Finset.sdiff_sdiff_eq_self hr] at hb
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hb
  exact mem_filter.mpr ⟨hm,ha,not_disjoint_iff.mpr
    ⟨i,mem_filter.mpr ⟨hr hi,i,hi,tch_refl hL i⟩,hi'⟩⟩

lemma edge_le (A : D.Dynamics P ε) (k : ℕ) :
    8/Real.log 2 * (6*endCost P ε/2^k) ≤ edgeCost P ε * (1/2^k) := by
  have := Real.log_pos (one_lt_two : (1:ℝ)<2)
  have := vConstant_pos P
  have := A.S.small.range.1
  rw [edgeCost,div_eq_mul_one_div (6 * _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)

variable (room : JetRoom A) (hc : A.Critical g m) (n : ℕ) (hf : InRange R f)
include room hc hf

theorem single_edge (hx : Limit.Layer X) (hr : Limit.Layer R) (hg : WeakGap X R k) :
    jetTail (jetLimit A g m n f X) ≤ 2^X.card * edgeCost P ε * (1/2^k) := by
  rcases hg with rfl | hg
  · have hb := (infinite_jet room hc n (hf.radius A) hx).2
    simp only [jetSize,Pi.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      show (![1,0,0] : Fin 3 → ℂ) 2 = 0 from rfl,sub_zero] at hb
    simp only [pow_zero,div_one,mul_one,edgeCost,jetTail,← mul_assoc]
    linarith only [hb,norm_nonneg (jetLimit A g m n f X 0 - 1)]
  have hd : Disjoint X R := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,hj⟩ := hg i hi i hi'
    rw [sub_self,abs_zero] at hj; linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
  have ht := jet_limit room hc n (hf.radius A) hx
  refine le_of_tendsto ((ht 1).norm.add ((ht 2).norm.div_const 2)) ?_
  filter_upwards [window_eventually hx,window_eventually hr] with s hs ht'
  have hw : X ⊆ window s \ R := fun _ h => mem_sdiff.mpr ⟨hs h,disjoint_left.mp hd h⟩
  refine (plain_extra_root room hc n (hf.radius A) (window_lev _) sdiff_subset hw
    (weak_buffer (P := P) P.odd.pos hg (window_lev _) hs ht')
    (fun x h => hf.2 x (window_lev _ _ (mem_sdiff.mp h).1) (mem_sdiff.mp h).2)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (edge_le A k) (by positivity)

theorem two_edge (hx : Limit.Layer X) (hy : Limit.Layer Y) (hd : Disjoint X Y)
    (hr : Limit.Layer R) (hg : WeakGap X Y k ∨ WeakGap (X ∪ Y) R k) :
    let u := jetLimit A g m n f
    jetSize (u (X ∪ Y) - jetTimes (u X) (u Y)) ≤ 2^(X.card+Y.card) * (edgeCost P ε * (1/2^k))
      ∨ jetTail (u (X ∪ Y) - jetTimes (u X) (u Y)) ≤
        3 * 2^(X.card+Y.card) * (edgeCost P ε * (1/2^k)) := by
  intro u
  by_cases hxy : BlockGap X Y (k+1:ℝ)
  · left
    refine (infinite_jet_connected room hc n (hf.radius A) hx hy hd hxy).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (edge_le A k) (by positivity)
  right
  have hg : WeakGap (X ∪ Y) R k := hg.elim (fun h => Or.inl (h.resolve_right hxy)) id
  have hh := single_edge room hc n hf (X := X ∪ Y)
    (fun x h => (mem_union.mp h).elim (hx x) (hy x)) hr hg
  have h₁ := single_edge room hc n hf hx hr (hg.imp_right fun h x hx => h x (mem_union_left _ hx))
  have h₂ := single_edge room hc n hf hy hr (hg.imp_right fun h x hx => h x (mem_union_right _ hx))
  rw [card_union_of_disjoint hd] at hh
  have hu := (infinite_jet room hc n (hf.radius A) hx).1
  have hv := (infinite_jet room hc n (hf.radius A) hy).1
  refine (tail_sub _ _).trans ((add_le_add hh ((tail_times _ _).trans (add_le_add
    (mul_le_mul h₁ hv (by unfold jetSize; positivity) (by have := edge_nonneg A; positivity))
    (mul_le_mul hu h₂ (by unfold jetTail; positivity) (by positivity))))).trans_eq ?_)
  rw [pow_add]; ring

end
end ConformalPhi4.Volume
