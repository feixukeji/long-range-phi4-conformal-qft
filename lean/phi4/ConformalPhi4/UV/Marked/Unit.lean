import ConformalPhi4.UV.Marked.Anchor

/-! 在观察层把整个平移收入一个单位活动度。补集按闭块接触排除，
故等式也适用于混合铺砌。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Ins Polymer Extraction
attribute [local irreducible] Dg
variable {s : SD} (v : VB s) {Ω : ℕ → Finset Pos} {x₀ : Blk}
  {n r j : ℕ} {u : Sm} {Z : Finset Blk}

def shiftedUnit (Ω : ℕ → Finset Pos) (n : ℕ) (Z : Finset Blk) (u : Sm)
    (X : Finset Blk) (φ : Sm) := v.B.unitF Ω v.B.V n Z X (u+φ)

theorem unit_identity (h : Levels s.L Ω) (h₀ : x₀ ∈ act Ω 0)
    (hz : Z ⊆ tl s.L Ω n) (hy : yv s.L Ω x₀ n ∈ Z)
    (hu : ∀ x ∈ tl s.L Ω n, x ∉ Z → (fld v.P s.L s.odd).p x u = 0) (φ : Sm) :
    v.B.ZZ Ω v.B.V n (u+φ) =
      v.B.InsZ Ω v.B.V x₀ n (shiftedUnit v Ω n Z u) φ := by
  classical
  rw [← Bulk.InsZ_unit (x₀ := x₀) h h₀ n hz hy,Bulk.InsZ_eq h h₀,Bulk.InsZ_eq h h₀]
  refine sum_congr rfl fun X _ => ?_
  unfold shiftedUnit
  by_cases hx : Z ⊆ X
  swap
  · rw [Bulk.unitF_sub hx,zero_mul,zero_mul]
  congr 1
  refine gOut_congr (tch_refl h.odd.pos) ?_ ?_
  · intro x hm hn
    have hv := (v.B.nice_V x).loc (u+φ) φ (fun y he => by
      rw [mem_singleton.mp he,add_sub_cancel_right]; exact hu x hm (fun h' => hn (hx h')))
    simp [Bulk.Vv,hv]
  intro Y hm hd
  by_cases hc : Conn (Tch s.L) Y
  · have hb := Bulk.Kv_bd (V0 := v.B.V) v.fl v.est v.sm.s156.κ_nonneg
      v.sm.s156.p_nonneg v.R2 h n Y (mem_polys.mpr ⟨hm,hc.1⟩)
    exact hb.1.loc _ _ (fun x he => by
      rw [add_sub_cancel_right]; exact hu x (hm he) (fun h' => disjoint_left.mp hd (hx h') he))
  rw [Bulk.Kv_conn h n Y hc]
  rfl

theorem shiftedUnit_stable (h : Levels s.L Ω) {Ω' : ℕ → Finset Pos}
    (h' : Levels s.L Ω') (hn : 1 ≤ n) {X : Finset Blk} (hx : Bk Ω n X) (hx' : Bk Ω' n X)
    (Z : Finset Blk) (u : Sm) :
    shiftedUnit v Ω n Z u X = shiftedUnit v Ω' n Z u X :=
  funext fun _ => Bulk.unitF_local v.fl v.est v.sm.s156.κ_nonneg
    v.sm.s156.p_nonneg v.R2 h h' hn hx hx' _

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {f : Test} {R : ℝ}

def first (H : Ready W w e) (O : Orbit P e) (n j r : ℕ) (f : Test) :=
  shiftedUnit (H.volumeData O) (boxes P.L j) n (anchor n r) (insertionShift H O n n f)

theorem first_mark (H : Ready W w e) (O : Orbit P e) (n : ℕ)
    (hf : HasCompactSupport f) (hr : InBall R f) (hb : R+2 ≤ (r:ℝ)) :
    let B := (H.volumeData O).B
    ∀ᶠ j in atTop, ∀ ψ : Sm,
      B.ZO (boxes P.L j) B.V (fun φ => Real.exp (observe P e n f φ)) n ψ =
        Real.exp (varianceAt H O n n f / 2 + observe P e n f ψ) *
          (Real.exp (-B.EΩ (boxes P.L j) n) *
            B.InsZ (boxes P.L j) B.V ⟨0,0⟩ n (first H O n j r f) ψ) := by
  intro B
  filter_upwards [front H O n hf,anchor_active P.L180 n r,eventually_ge_atTop n] with j hj ha hn ψ
  obtain ⟨h₀,hy⟩ := origin_in P.odd P.L180 ha
  have hu := unit_identity (H.volumeData O) (boxes_levels P.odd P.L180 j) h₀
    (fun _ hx => mem_tl.mpr (Or.inr (ha hx))) hy (shift_local H O n hf hr hb ha) ψ
  exact (hj n hn ψ).trans (congrArg (fun z =>
    Real.exp (varianceAt H O n n f / 2 + observe P e n f ψ) *
      (Real.exp (-B.EΩ (boxes P.L j) n) * z)) hu)

end
end ConformalPhi4.Flow.FC.UV.Marked
