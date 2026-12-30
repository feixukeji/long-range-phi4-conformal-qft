import ConformalPhi4.UV.Bulk.Polynomial

/-! Wick 势在任意单块上的混合方向比较。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {X : Finset Blk} {l : Blk} {h d b c c' : ℝ} {g m g' m' : ℂ}
local notation "U" => Space (singleton l)

structure Near (b d : ℝ) (x y : ℂ) : Prop where
  fst : ‖x‖ ≤ b
  snd : ‖y‖ ≤ b
  gap : ‖x-y‖ ≤ b*d

lemma Near.deg {x y : ℂ} (H : Near b d x y) (hh : 0 < h) (hd : 0 ≤ d) (φ : Space X) :
    Deg h d φ 0 b (fun _ => x) (fun _ => y) :=
  Deg.param hh hd φ H.fst H.snd H.gap

lemma Near.mono {x y : ℂ} {a : ℝ} (H : Near a d x y) (hd : 0 ≤ d) (ha : a ≤ b) :
    Near b d x y :=
  ⟨H.fst.trans ha,H.snd.trans ha,H.gap.trans (mul_le_mul_of_nonneg_right ha hd)⟩

lemma Near.ofReal (hc : |c| ≤ b) (hc' : |c'| ≤ b) (he : |c-c'| ≤ b*d) :
    Near b d c c' := by
  constructor
  · rwa [Complex.norm_real,Real.norm_eq_abs]
  · rwa [Complex.norm_real,Real.norm_eq_abs]
  · rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma Near.same (x : ℂ) (hd : 0 ≤ d) (hx : ‖x‖ ≤ b) : Near b d x x :=
  ⟨hx,hx,by rw [sub_self,norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hx) hd⟩

def two (h b : ℝ) := (2*h)^2+b
def four (h b : ℝ) := (2*h)^4 + 2*(2*(‖(6:ℂ)‖*b)*(2*h)^2) + 2*(‖(3:ℂ)‖*(2*b)^2)
def potCost (h b : ℝ) := 2*(b*four h b)+2*(b*two h b)

lemma two_nn (h : ℝ) (hb : 0 ≤ b) : 0 ≤ two h b := by unfold two; positivity
lemma four_nn (h : ℝ) (hb : 0 ≤ b) : 0 ≤ four h b := by unfold four; positivity
lemma potCost_nn (h : ℝ) (hb : 0 ≤ b) : 0 ≤ potCost h b := by
  have ht := two_nn h hb
  have hf := four_nn h hb
  unfold potCost; positivity

lemma wick_pair {v : Space X → ℝ} {φ : Space X} (hc : Near b d c c')
    (hu : Deg h d φ 1 h (fun x => (v x:ℂ)) (fun x => (v x:ℂ))) :
    Deg h d φ 4 (four h b) (fun x => (wick4 c (v x):ℂ)) (fun x => (wick4 c' (v x):ℂ)) ∧
    Deg h d φ 2 (two h b) (fun x => (wick2 c (v x):ℂ)) (fun x => (wick2 c' (v x):ℂ)) := by
  have hv := hc.deg hu.hh hu.hd φ
  have hz (z : ℂ) := Deg.scalar hu.hh hu.hd φ z
  unfold wick4 wick2
  push_cast
  exact ⟨((hu.pow 4).sub (((hz 6).mul hv).mul (hu.pow 2))).add ((hz 3).mul (hv.pow 2)),
    (hu.pow 2).sub hv⟩

def density (g m : ℂ) (c : ℝ) (y : E3) (φ : U) :=
  g * (wick4 c (blockValue φ y):ℂ) + m * (wick2 c (blockValue φ y):ℂ)

lemma one_integral (g m : ℂ) (c : ℝ) :
    potential (X := {l}) (hσ := (show 2 ≤ 6 by decide)) Set.univ g m c =
      (fun φ : U => ∫ y in cb l, density g m c y φ) := by
  have he : (univ : Finset (↥({l} : Finset Blk))) = {⟨l,mem_singleton_self l⟩} := by
    ext x; simp [Subtype.ext_iff,mem_singleton.mp x.property]
  funext φ
  simp only [potential,he,sum_singleton,Set.univ_inter]
  rfl

lemma density_meas (g m : ℂ) (c : ℝ) (φ : U) :
    AEStronglyMeasurable (fun y => density g m c y φ) (volume.restrict (cb l)) := by
  have ht : ContinuousOn (blockValue φ) (cube l.pos) := ((fieldHasTraces φ).1 _ _).1
  apply ContinuousOn.aestronglyMeasurable _ (cb_meas _)
  refine ContinuousOn.mono (s := cube l.pos) ?_ cb_sub_cube
  unfold density wick4 wick2; fun_prop

lemma potential_pair (B : TraceBound 6 (by decide) {l}) (hh : 1 ≤ h)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : Near b d g g') (hm : Near b d m m')
    (hc : Near b d c c') (φ : U) :
    Deg h d φ 4 (10*potCost h b)
      (potential Set.univ g m c) (potential Set.univ g' m' c') := by
  have hp := zero_lt_one.trans_le hh
  have hr (g m c) := B.potential_regular MeasurableSet.univ g m c
  rw [one_integral,one_integral]
  refine Deg.integral hp hd (potCost_nn _ hb) (density_meas g m c) (density_meas g' m' c')
    (by rw [← one_integral]; exact hr _ _ _) (by rw [← one_integral]; exact hr _ _ _) ?_ φ
  intro y hy x
  obtain ⟨h₄,h₂⟩ := wick_pair (v := fun ψ : U => blockValue ψ y) hc
    (Deg.read B hh hd x ⟨l,mem_singleton_self l⟩ (cb_sub_cube hy) (zeroIndex 2))
  exact ((hg.deg hp hd x).mul h₄).add ((hm.deg hp hd x).mul h₂)


end
end ConformalPhi4.Flow.FC.UV.Bulk

