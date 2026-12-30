import ConformalPhi4.Limit.RootSource

/-! 尚未收缩到单块的有限前段。只在零场读喷射，故初始层可用 2κ。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B κ R M T H : ℝ} {A : D.Dynamics P ε} {r : ℕ} {f : Test}

lemma rootSize_large {w : Data A} (hb : 0 ≤ B)
    (h : large A 0 0 κ w ≤ ENNReal.ofReal B) : RootSize A w B := by
  let u X := fieldNorm A.S.rg.h κ (w X)
  let b := fun X => if IsPoly P.L 0 X ∧ origin 0 ∈ X then (u X).toReal else 0
  have hp (X) : 0 ≤ b X := by unfold b; split <;> positivity
  have hl (X) (hx : IsPoly P.L 0 X) (ho : origin 0 ∈ X) : ENNReal.ofReal (b X) = u X := by
    rw [show b X = (u X).toReal from if_pos ⟨hx,ho⟩,ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm P.odd.pos le_rfl hx u).trans h)
  refine ⟨b,hp,fun X hx ho => ?_,fun S => ?_⟩
  · rw [hl X hx ho]
    simpa [largeReg,gradientEnergy,u] using fieldJet_le_fieldNorm_mul A.S.rg.h κ (w X) 0
  have hu : polymerNorm P.L 0 0 (fun X => ENNReal.ofReal |b X|) ≤ ENNReal.ofReal B := by
    refine (polymerNorm_mono_poly (v := u) ?_).trans h
    intro X hx
    rw [abs_of_nonneg (hp _)]
    by_cases ho : origin 0 ∈ X
    · exact (hl X hx ho).le
    simp [b,ho]
  let V := insert (origin 0) ((S.biUnion id).filter fun x => x.lev = 0)
  have hv : Layer V := fun x hx => (mem_insert.mp hx).elim
    (fun he => by rw [he]; rfl) (fun he => (mem_filter.mp he).2)
  have hn (X) (hx : ¬ Cluster.Conn (Tch P.L) X) : b X = 0 :=
    if_neg fun h => hx h.1.1
  have hs := finite_pinned hb hu hv hn (mem_insert_self _ _)
  simp only [abs_of_nonneg (hp _)] at hs
  refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (base_eight P) X.card) (hp X)) ?_
  rw [← sum_filter_of_ne (f := fun X => base P^X.card * b X) (p := fun X => IsPoly P.L 0 X ∧ origin 0 ∈ X)
    (fun X _ h' => by_contra fun hn => h' (mul_eq_zero_of_right _ (show b X = 0 from if_neg hn)))]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun X _ _ => mul_nonneg (pow_nonneg (base_pos P).le _) (hp X))) hs
  intro X hx
  obtain ⟨hX,hx,ho⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun y hy => mem_insert_of_mem (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨X,hX,hy⟩,hx.2 _ hy⟩)),ho⟩

lemma RootSize.mono {w : Data A} (hw : RootSize A w B) (h : B ≤ H) : RootSize A w H := by
  obtain ⟨b,hb,hi,hs⟩ := hw
  exact ⟨b,hb,hi,fun S => (hs S).trans h⟩

theorem rootSize_run (src : SourceEstimate D P ε T H) (sh : ShiftEstimate D P ε C)
    (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (n m : ℕ) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (ht : mass (f ∘ euclid) ≤ T) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    RootSize A (run A g μ n (blocks r) f (offset A n f) m)
      ((H*T+C)^m * initialCost A M r) := by
  obtain ⟨k,hk,hi,hv⟩ := shifted_unit hc he hs n hf hr
  have hj := (encloses_blocks hr hf.1).located hf.compact
  have hn : 0 ≤ T := (integral_nonneg (fun _ => abs_nonneg _)).trans ht
  have hni : 0 ≤ initialCost A M r := by unfold initialCost shiftCost unitCost; positivity
  have hnc := add_nonneg (mul_nonneg hH hn) hC
  rw [run,← hk]
  apply rootSize_large (κ := if m = 0 then 2*P.κ else P.κ) (by positivity)
  rw [ENNReal.ofReal_mul (pow_nonneg hnc _),ENNReal.ofReal_pow hnc]
  exact (finite_steps src sh hc n hi hj ht hH hC m).trans (mul_le_mul_of_nonneg_left hv zero_le)

end
end ConformalPhi4.Limit
