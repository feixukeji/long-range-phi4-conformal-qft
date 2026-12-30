import ConformalQFT.TwistPassMoment

/-! Moving backgrounds and noise are kept separate. A bound on the
large-field regulator gives two powers of the fluctuation regulator
after translation by a locally convergent background. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600

def ShiftBound (κ α : ℝ) (X : Finset Blk) (d : ℕ) (f : ℕ → Sm → ℂ) :=
  ∀ (r : ℕ → ℕ), Tendsto r atTop atTop → ∀ {φ : ℕ → Sm} {ψ : Sm}, Loc φ ψ →
    Tame κ α X d (fun n ζ => f (r n) (φ n + ζ))

def OnMark (κ : ℝ) (X : Finset Blk) (f : ℕ → Sm → ℂ) :=
  ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
    (∀ (β : Type) [MeasurableSpace β] (y : β → Sm), Volume.OnBlocks X y →
      Measurable fun t => f n (y t)) ∧
    ∀ φ, ‖f n φ‖ ≤ C * largeReg (2*κ) (restrict X φ)

variable {κ α : ℝ} {X : Finset Blk} {d : ℕ} {f : ℕ → Sm → ℂ} {g : Sm → ℂ}
    {r : ℕ → ℕ} {φ : ℕ → Sm} {ψ : Sm}

lemma Moves.shift (h : Moves f g) (hr : Tendsto r atTop atTop) (hφ : Loc φ ψ) :
    Moves (fun n ζ => f (r n) (φ n + ζ)) (fun ζ => g (ψ + ζ)) :=
  fun _ ht _ _ hζ => h _ (hr.comp ht) ((hφ.comp ht).add hζ)

lemma Tame.comp (h : Tame κ α X d f) (hr : Tendsto r atTop atTop) : Tame κ α X d (f ∘ r) := by
  obtain ⟨M,hM,hb⟩ := h
  exact ⟨M,hM,hr.eventually hb⟩

lemma ShiftBound.at_zero (h : ShiftBound κ α X d f) : Tame κ α X d f := by
  simpa only [id_eq,zero_add] using h id tendsto_id (loc_const 0)

lemma shifted_large (hk : 0 < κ) (ha : 0 < α) (ζ : Sm) (X : Finset Blk) :
    largeReg (2*(2*κ)) (restrict X ζ) ≤ weight κ α X ζ ^ 2 := by
  simp only [weight,fluctReg,largeReg,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp,
    Nat.cast_ofNat]
  linarith only [mul_nonneg hk.le (CubeSobolev.gradient_nn (restrict X ζ)),
    mul_nonneg ha.le (CubeSobolev.mass_nn (restrict X ζ))]

lemma OnMark.shift (h : OnMark κ X f) (hk : 0 < κ) (ha : 0 < α) :
    ShiftBound κ α X 2 f := by
  intro r hr φ ψ hφ
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨M,hM,hM'⟩ := largeReg_locally_bounded (by positivity : 0 ≤ 2*(2*κ)) (restrict X ψ)
  refine ⟨C*M,by positivity,?_⟩
  filter_upwards [hr.eventually hb,(hφ X).eventually hM'] with n hn hmn
  refine ⟨hn.1 Sm (fun ζ => φ n + ζ) (fun _ _ y _ =>
    measurable_const.add (Volume.eval_meas (DCutoff.euclid y))),fun ζ => ?_⟩
  refine (hn.2 _).trans ?_
  rw [mul_assoc,restrict,map_add]
  exact mul_le_mul_of_nonneg_left ((largeReg_add_le (by positivity : 0 ≤ 2*κ) _ _).trans
    (mul_le_mul hmn (shifted_large hk ha ζ X) (Real.exp_pos _).le hM)) hC

lemma patch_shift {F : ℕ → Patch X → ℂ} {G : Patch X → ℂ}
    (h : ∀ (r : ℕ → ℕ), Tendsto r atTop atTop → ∀ {φ : ℕ → Sm} {ψ : Sm}, Loc φ ψ →
      PatchLimit atTop κ α (fun n z => F (r n) (z + restrict X (φ n)))
        (fun z => G (z + restrict X ψ))) :
    Moves (fun n ζ => F n (restrict X ζ)) (fun ζ => G (restrict X ζ)) ∧
    ShiftBound κ α X 1 (fun n ζ => F n (restrict X ζ)) := by
  constructor
  · intro r hr φ ψ hφ
    have ht := ((h r hr hφ).1 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : Patch X))))
    simpa only [Function.comp_def,id_eq,zero_add] using ht
  intro r hr φ ψ hφ
  obtain ⟨M,hM,H⟩ := (h r hr hφ).2
  refine ⟨M,hM,?_⟩
  filter_upwards [H] with n hn
  have he : (fun ζ => F (r n) (restrict X (φ n + ζ))) =
      (fun z => F (r n) (z + restrict X (φ n))) ∘ restrict X := by
    funext ζ
    rw [Function.comp_apply,add_comm (φ n),restrict,map_add]
  rw [he]
  refine ⟨hn.1.measurable.comp (restrictSmooth_measurable _ _ _),fun ζ => ?_⟩
  rw [pow_one,add_comm (φ n),restrict,map_add]
  exact hn.2 (restrict X ζ)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
