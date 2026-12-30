import ConformalPhi4.BMSLocalSmooth

/-! 从 B3、B4 的逐场界到物理坐标的方向喷射。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical JetK
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

theorem region_meas (X : Finset Blk) : MeasurableSet (blockRegion X) :=
  X.measurableSet_biUnion fun x _ => cb_meas x

theorem potential_full (g m : ℂ) (c : ℝ) :
    potential (hσ := hσ) (blockRegion X) g m c = potential (X := X) Set.univ g m c := by
  funext φ
  unfold potential
  refine sum_congr rfl fun x _ => ?_
  have hs : cb x.val ⊆ blockRegion X := Set.subset_iUnion_of_subset x.val
    (Set.subset_iUnion_of_subset x.property (Set.Subset.refl _))
  rw [Set.inter_eq_self_of_subset_right hs, Set.univ_inter]

theorem stableJet {h t g : ℝ} {Y : Set E3} {V : Field σ hσ X → ℂ}
    (hv : StablePotential h t g Y V) (φ : Field σ hσ X) :
    fieldJet h (fun ψ => Complex.exp (-V ψ)) φ ≤
      ENNReal.ofReal (2 ^ X.card * Real.exp (-(g/4) * quarticOn Y φ)) := by
  refine (hv φ).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
  exact pow_le_pow_right₀ (by norm_num) (card_filter_le _ _)

theorem local_direction (P : CPar) {L : ℕ} {x : Blk} {f : Sm} (hf : pn P L x f ≤ 1) :
    C2 x.pos (lv P L x.lev f) ≤ P.h := by
  rw [pn_apply,inv_mul_le_iff₀ (hpos P),mul_one] at hf
  exact hf

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

abbrev fieldAt (X : Finset Blk) := restrictSmooth O.S.par.σ O.S.rg.hσ X

theorem hpos : 0 < O.S.rg.h := Flow.FC.hpos O.S.par

theorem trace_one (x : Blk) : TraceBound O.S.par.σ O.S.rg.hσ {x} :=
  O.traceBound (j := x.lev) (by simp)

theorem V_eq (x : Blk) (φ : Sm) :
    potential Set.univ (O.x x.lev).g (O.x x.lev).m (O.ck x.lev)
      (O.fieldAt {x} (O.scale x.lev φ)) = (O.V x φ : ℂ) := by
  rw [O.xg, O.xm]
  have h := potential_restrictSmooth O.S.par P.odd O.S.rg.hσ (j := x.lev) (X := {x})
    (by simp) φ (O.gk x.lev) (O.μk x.lev) (O.ck x.lev)
  rw [sum_singleton] at h
  exact h

theorem Vt_eq (x : Blk) (φ : Sm) :
    potential Set.univ (O.x x.lev).g (O.x x.lev).m (O.ct x.lev)
      (O.fieldAt {x} (O.scale x.lev φ)) = (O.Vt x φ : ℂ) := by
  rw [O.xg, O.xm]
  have h := potential_restrictSmooth O.S.par P.odd O.S.rg.hσ (j := x.lev) (X := {x})
    (by simp) φ (O.gk x.lev) (O.μk x.lev) (O.ct x.lev)
  rw [sum_singleton] at h
  exact h

theorem ct_eq (i : ℕ) : O.ct i = (P.L:ℝ)^(-(3-e)/2) * (O.D i).Cp 0 := by
  unfold ct
  rw [show -(2*scalingDimension e) = -(3-e)/2 by unfold scalingDimension; ring]

theorem B3 (he : P.A*e ≤ 1) (x : Blk) (φ f : Sm) (hf : O.fldO.p x f ≤ 1) :
    JetK.J (fun s : ℝ => ((Real.exp (-O.bulk.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 ≤ 2 := by
  let i := x.lev
  let v := potential (X := {x}) (hσ := O.S.rg.hσ) Set.univ (O.x i).g (O.x i).m (O.ct i)
  have hv := ((O.local_est i).stability {x} i (by simp [i]) (blockRegion {x})
    (region_meas _) (Set.Subset.refl _) _ _ (O.coupling6 he i)).2.1
  have hs : StablePotential O.S.rg.h O.S.rg.t O.S.gbar (blockRegion {x}) v := by
    unfold v
    rw [O.ct_eq, ← potential_full]
    exact hv
  have hj := jet_restrict ((O.trace_one x).potential_smooth MeasurableSet.univ
    (O.x i).g (O.x i).m (O.ct i)).neg.cexp O.hpos (O.scale i φ) (O.scale i f)
    (by simpa using! local_direction O.S.par (L := P.L) (x := x) hf)
  have hjet := hj.trans (stableJet hs _)
  have hnon : 0 ≤ quarticOn (blockRegion {x}) (O.fieldAt {x} (O.scale i φ)) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg O.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  have heq : (fun s : ℝ => ((Real.exp (-O.bulk.Vt x (φ+s • f)) : ℝ) : ℂ)) =
      fun s : ℝ => Complex.exp (-v (O.fieldAt {x} (O.scale i φ+s • O.scale i f))) := by
    funext s
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← map_smul, ← map_add]
    exact congrArg (fun t => Complex.exp (-t)) (O.Vt_eq x _).symm
  rw [heq]
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp (hjet.trans
    (ENNReal.ofReal_le_ofReal ?_))
  rw [card_singleton,pow_one]
  exact mul_le_of_le_one_right (by norm_num) hq

theorem p_eq (x : Blk) (ζ φ : Sm) :
    localP (O.x x.lev).g (O.x x.lev).m (O.ck x.lev) (O.ct x.lev)
      (O.fieldAt {x} (O.scale x.lev ζ)) (O.fieldAt {x} (O.scale x.lev φ)) =
      (Pfun O.V O.Vt ζ x φ : ℂ) := by
  unfold localP
  rw [← map_add, ← map_add, O.V_eq, O.Vt_eq, Pfun, Complex.ofReal_sub,
    Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_neg]

theorem B4 (x : Blk) (ζ φ f : Sm) (hf : O.fldO.p x f ≤ 1) :
    JetK.J (fun t : ℝ => ((Pfun O.bulk.V O.bulk.Vt ζ x (φ+t • f) : ℝ) : ℂ)) 0 ≤
      P.bulkCoeff * e ^ (1/4:ℝ) * O.fldO.Gh x ζ φ := by
  let i := x.lev
  let r := O.fieldAt {x}
  let q := r (O.scale i ζ)
  let u := r (O.scale i φ)
  let K := localP (l := x) (hσ := O.S.rg.hσ) (O.x i).g (O.x i).m (O.ck i) (O.ct i)
  have hb := ((O.local_est i).pBound x _ _ (1/64) (by norm_num) (by norm_num) (O.adm i).couplings).1
  have hn : jointNorm O.S.rg.h P.κ O.S.par.α₀ K ≤ ENNReal.ofReal (P.CL * O.S.gbar ^ (1/4:ℝ)) := by
    unfold K
    rw [O.ct_eq]
    exact hb
  have hjet := jet_restrict ((O.trace_one x).localP_smooth (O.x i).g (O.x i).m
    (O.ck i) (O.ct i) q) O.hpos (O.scale i φ) (O.scale i f)
    (by simpa using! local_direction O.S.par (L := P.L) (x := x) hf)
  have hq : fieldJet O.S.rg.h (K q) u / ENNReal.ofReal (jointReg P.κ O.S.par.α₀ q u) ≤
      ENNReal.ofReal (P.CL * O.S.gbar ^ (1/4:ℝ)) :=
    (le_iSup_of_le q (le_iSup_of_le u le_rfl) : _ ≤ jointNorm O.S.rg.h P.κ O.S.par.α₀ K).trans hn
  have hreg : jointReg P.κ O.S.par.α₀ q u = O.fldO.Gh x ζ φ := by
    have h := jointReg_level O.S.par P.odd O.S.rg.hσ (X := {x}) (j := x.lev) (by simp) ζ φ
    rw [prod_singleton] at h
    exact h
  rw [hreg] at hq
  have hg := zero_lt_one.trans_le (O.fldO.one_le_Gh x ζ φ)
  have h₁ := hjet.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hg).ne'
    ENNReal.ofReal_ne_top).mp hq)
  have h₂ : P.CL * O.S.gbar ^ (1/4:ℝ) ≤ P.bulkCoeff * e ^ (1/4:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (O.S.scales.upper_pow (by norm_num : (0:ℝ) ≤ 1/4)) P.Cp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg O.S.sm.range.1.le _)
  have heq : (fun t : ℝ => ((Pfun O.bulk.V O.bulk.Vt ζ x (φ+t • f) : ℝ) : ℂ)) =
      fun t : ℝ => K q (r (O.scale i φ+t • O.scale i f)) := by
    funext t
    rw [← map_smul, ← map_add]
    exact (O.p_eq x ζ _).symm
  rw [heq]
  have hc := P.bulkCoeff_pos
  have he := O.S.sm.range.1
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ P.bulkCoeff * e ^ (1/4:ℝ) * O.fldO.Gh x ζ φ)).mp
  rw [ENNReal.ofReal_mul (by positivity)]
  exact h₁.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h₂) zero_le)

end Orbit
end
end ConformalPhi4.BMS
