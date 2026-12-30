import ConformalPhi4.UV.Infrared
import ConformalPhi4.WardTerminalOrbit
import ConformalPhi4.BMSVolumeData

/-! 用逐层的有限个内部胞腔和零末场直接读出定理 F 的特征泛函。 -/
open MeasureTheory Set Filter Topology
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- 每层含有上一粗层全部子块及十倍边长的缓冲区。 -/
def boxes (L j : ℕ) : ℕ → Finset Pos
  | i => if i ≤ j then
    let r : ℤ := (11 * (L:ℤ)) ^ (j-i)
    Fintype.piFinset fun _ => Finset.Icc (-r) r
  else ∅

variable {L j : ℕ}

theorem boxes_levels (ho : Odd L) (hl : 180 ≤ L) (j : ℕ) : Levels L (boxes L j) := by
  refine ⟨ho,hl,?_⟩
  intro i a ha b hb
  by_cases h : i+1 ≤ j
  · rw [boxes,if_pos h] at ha
    rw [boxes,if_pos (show i ≤ j by omega)]
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
    have h₁ := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha k))
    let r := (11 * (L:ℤ)) ^ (j-(i+1))
    have hr : 1 ≤ r := one_le_pow₀ (by omega)
    have h₂ : |(L:ℤ) * a k| ≤ L * r := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg L)]
      exact mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg L)
    change |b k| ≤ (11 * (L:ℤ)) ^ (j-i)
    rw [show j-i = j-(i+1)+1 by omega,pow_succ]
    change |b k| ≤ r * _
    have h₄ := abs_add_le (b k - L * a k) (L * a k)
    rw [sub_add_cancel] at h₄
    nlinarith [hb k]
  · simp [boxes,h] at ha

theorem boxes_active (_ho : Odd L) (hl : 180 ≤ L) (j : ℕ) :
    (up (L := L))^[j] ⟨0,0⟩ ∈ act (boxes L j) j := by
  have he : par L 0 = 0 := by
    funext k
    simp only [par,Pi.zero_apply,zero_add]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hz : (up (L := L))^[j] ⟨0,0⟩ = ⟨j,0⟩ := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,up,he]
  rw [hz]
  refine mem_act.mpr ⟨rfl,?_⟩
  simp [boxes]

theorem boxes_cover (ho : Odd L) (hl : 180 ≤ L) (R : ℕ) :
    ∀ᶠ j : ℕ in atTop, Bxk R ⊆ mg L (boxes L j) 0 := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show 1 < L by omega)
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop R] with j hj hr
  intro x hx
  obtain ⟨u,w⟩ := mem_Bxk.mp hx
  rw [show x = ⟨0,x.pos⟩ from Blk.ext u rfl]
  refine lev_S (boxes_levels ho hl j) hj (boxes_active ho hl j) fun k => ?_
  simp only [Pi.zero_apply,sub_zero]
  exact (w k).trans (by exact_mod_cast hr)

variable {s : SD} {v : VB s} {I : InsD v} {f : E3 → ℝ} {c x C : ℝ} {R : ℕ}

def ratio (v : VB s) (f : E3 → ℝ) (c : ℝ) (j : ℕ) :=
  v.B.ZO (boxes s.L j) v.B.V (Oc f c) j 0 / v.B.Zi (boxes s.L j) v.B.V j 0

def finiteChar (v : VB s) (f : E3 → ℝ) (j : ℕ) :=
  read (ratio v f 0 j) (ratio v f (-(Real.pi/2)) j)

theorem Insert.estimate (hi : Insert I f R c x C)
    (hz : ∀ Λ, v.B.Reg v.C₁ Λ 0) :
    ∀ᶠ j in atTop, 0 < v.B.Zi (boxes s.L j) v.B.V j 0 ∧
      |ratio v f c j - x| ≤ C * I.θ^j := by
  obtain ⟨_,_,_,H⟩ := prof_of irCutoff
  obtain ⟨_,_,b,_,_,_,_,he⟩ := ex_region H v
  obtain ⟨G,w,_⟩ := he b le_rfl
  filter_upwards [boxes_cover s.odd s.large R,eventually_ge_atTop 1] with j hj hj'
  exact (hi G w).main _ v.B.V
    ⟨boxes_levels s.odd s.large j,v.B.nice_V,fun _ _ => rfl,hj⟩ j j hj' le_rfl
    ⟨⟨0,0⟩,mem_Bxk.mpr ⟨rfl,by simp⟩,boxes_active s.odd s.large j⟩ 0 (hz _)

theorem Insert.tendsto (hi : Insert I f R c x C)
    (hz : ∀ Λ, v.B.Reg v.C₁ Λ 0) : Tendsto (ratio v f c) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one I.si.θ_pos.le I.si.θ_lt).const_mul C
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hi.estimate hz] with j hj
  rw [Real.norm_eq_abs]
  exact hj.2

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {B : Thresholds P} {w : Weights} {a : ℝ} {ha : 0 < a} {π : Law}

theorem IR.box_limit (H : Ready B w e) (O : Orbit P e)
    (hπ : IR (scalingDimension e) ρ O.g O.m ha π)
    {p : 𝓢(R3,ℝ)} (hp : HasCompactSupport p) :
    Tendsto (finiteChar (H.volumeData O) (fU (scalingDimension e) (a*N.ℓ) p))
      atTop (𝓝 (char π p)) := by
  have hd := O.S.M.delta
  have he : HΔ (B.data O.S) :=
    ⟨O.S.M.rad,show 4 * O.S.D.Δ ≤ 3 from by linarith [O.S.delta_bounds.2]⟩
  have ht : 0 < a*N.ℓ := mul_pos ha N.length
  obtain ⟨r,T⟩ := fU_tst O.S.D.Δ ht hp
  obtain ⟨η,mw,hw⟩ := exists_SMw (H.volumeData O)
  let I := H.insertion O
  obtain ⟨x,C,hx⟩ := I.insP T 0
  obtain ⟨y,D,hy⟩ := I.insP T (-(Real.pi/2))
  have hπ' : IR (B.data O.S).D.Δ ρ O.g O.m ha π := by
    change IR O.S.D.Δ _ _ _ _ _; rw [hd]; exact hπ
  have hb := H.bare O ha
  rw [← hd] at hb ⊢
  rw [hπ'.char_eq he (H.regular O) hw (by change 2 ≤ (6:ℕ); decide) I O.S.M.moll N.length
    O.S.M.nrm hb p T hx hy]
  have hz : ∀ Λ, (H.volumeData O).B.Reg (H.volumeData O).C₁ Λ 0 := O.reg_zero B
  have h₁ := Insert.tendsto (I := I) (R := r) (f := fU O.S.D.Δ (a*N.ℓ) p)
    (x := x) (C := C) (c := 0) hx hz
  have h₂ := Insert.tendsto (I := I) (R := r) (f := fU O.S.D.Δ (a*N.ℓ) p)
    (x := y) (C := D) (c := -(Real.pi/2)) hy hz
  have hc : Continuous (Function.uncurry read) := by unfold Function.uncurry read; fun_prop
  exact (hc.tendsto (x,y)).comp (h₁.prodMk_nhds h₂)

end
end ConformalPhi4.Flow.FC.UV
