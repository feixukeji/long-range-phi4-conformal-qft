import ConformalPhi4.WardBulkKernelSymmetry
import ConformalPhi4.WardBulkPairs

/-! The translation- and reflection-invariant part of the initial
variation supported on a single block or two touching blocks. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open BMS.Wick Volume EndPoint FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
variable {X : Finset Blk} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def initialPair (A : D.Dynamics P ε) (g m : ℝ) : Data A :=
  fun Y φ => if IsPoly P.L 0 Y then
    pairAverage (halfShell D) g m (Frame.variance₀ A) φ * Complex.exp (-potentialAt A g m 0 Y φ)
    else 0

lemma initialPair_off (A : D.Dynamics P ε) (g m : ℝ) (ht : 2 < X.card) :
    initialPair A g m X = fun _ => 0 := by
  funext φ
  simp [initialPair,pairAverage,tX_empty ht]

lemma initialPair_real (A : D.Dynamics P ε) (g m : ℝ) : RealData (initialPair A g m) := by
  intro X φ
  have ha := A.input_real g m 0
  unfold initialPair
  split <;> simp only [map_mul,map_zero,pair_real,← Complex.exp_conj,
    map_neg,potentialAt,potential_real (Complex.conj_eq_iff_im.mpr ha.1)
      (Complex.conj_eq_iff_im.mpr ha.2.1)]

theorem initialPair_symmetry (A : D.Dynamics P ε) (g m : ℝ) :
    RemainderSymmetry P.L 0 (initialPair A g m) := by
  constructor
  · intro Y hy φ
    rw [initialPair,initialPair,if_pos hy,if_pos hy,pair_even hy.2,potentialAt,
      potential_neg MeasurableSet.univ]
    rfl
  · intro Y hy a φ ψ hr
    have ht := GridShift.poly P.odd.pos hy a
    have hv := GridShift.value (a := a) (φ := φ) (ψ := ψ) hr
    have hz := pair_isometry (GridShift.back a) (GridShift.pair_mp a Y) hv
      (w := halfShell D) (fun x y => by
        change halfShell D (x - (fun i => (a i:ℝ)) - (y - (fun i => (a i:ℝ)))) = _
        rw [sub_sub_sub_cancel_right]) g m (Frame.variance₀ A)
    have he := GridShift.potential_eq (a := a) (φ := φ) (ψ := ψ) hr
    rw [initialPair,initialPair,if_pos ht,if_pos hy,hz,potentialAt,potentialAt,he]
  intro Y hy i φ ψ hr
  have ht := (Mirror.poly i).mpr hy
  have hv := reflect_rel hr
  have hz := pair_isometry (Mirror.equiv i) (Mirror.pair_mp i Y) hv.value
    (w := halfShell D) (shell_reflect D i) g m (Frame.variance₀ A)
  rw [initialPair,initialPair,if_pos ht,if_pos hy,hz,potentialAt,potentialAt,hv.potential_eq]

theorem initialPair_eval (A : D.Dynamics P ε) (hX : IsPoly P.L 0 X) (g m : ℝ) (ζ : Sm) :
    let φ := restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ
    initialPair A g m X φ =
      (∫ z in tX X, (halfShell D (z.1-z.2) : ℂ) *
        (Ward1.v1 g m (Frame.variance₀ A) ((ζ:E3 → ℝ) z.1) : ℂ) *
        (Ward1.v1 g m (Frame.variance₀ A) ((ζ:E3 → ℝ) z.2) : ℂ)) *
        Complex.exp (-potentialAt A g m 0 X φ) := by
  dsimp only
  rw [initialPair,if_pos hX,pair_smooth hX.2]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
