import ConformalPhi4.BMSOrbitPotential

/-! 实际抽取函数的规范坐标表达式和势的递推。 -/
open Finset MeasureTheory
namespace ConformalPhi4.BMS.Orbit
open Flow Flow.FC Tiling Layers Classical
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

abbrev f0 (i : ℕ) := FSp.F0 O.coord (O.law i) id (O.realState i) (O.D i)
abbrev fx (i : ℕ) := FSp.Fx O.coord (O.law i) id (O.realState i) (O.D i)

def F0 (W : Finset Blk) (l : Blk) :=
  if l.lev = 0 then 0 else O.f0 (l.lev-1) (W.image (blockAtLayer 1)) (blockAtLayer 1 l)

def F1 (W : Finset Blk) (l : Blk) (φ : Sm) :=
  if l.lev = 0 then 0 else
    O.fx (l.lev-1) (W.image (blockAtLayer 1)) (blockAtLayer 1 l) (O.scale (l.lev-1) φ) -
    O.F0 W l

theorem lower_lift (i : ℕ) {W : Finset Blk} (hW : ∀ x ∈ W, x.lev = 1) :
    (liftX i W).image (blockAtLayer 1) = W := by
  unfold liftX
  rw [image_image]
  have h : W.image (blockAtLayer 1 ∘ liftB i) = W.image id :=
    image_congr fun x hx => Blk.ext (hW x hx).symm rfl
  rw [h,image_id]

theorem F0_lift (i : ℕ) {W : Finset Blk} (hW : ∀ x ∈ W, x.lev = 1) {l : Blk} (hl : l.lev = 1) :
    O.F0 (liftX i W) (liftB i l) = O.f0 i W l := by
  have ha : (liftB i l).lev = i+1 := by simp [liftB,hl]
  have hb : blockAtLayer 1 (liftB i l) = l := Blk.ext hl.symm rfl
  simp [F0,ha,hb,lower_lift i hW]

theorem F1_lift (i : ℕ) {W : Finset Blk} (hW : ∀ x ∈ W, x.lev = 1) {l : Blk} (hl : l.lev = 1)
    (φ : Sm) : O.F1 (liftX i W) (liftB i l) φ =
      O.fx i W l (O.scale i φ) - O.f0 i W l := by
  have ha : (liftB i l).lev = i+1 := by simp [liftB,hl]
  have hb : blockAtLayer 1 (liftB i l) = l := Blk.ext hl.symm rfl
  rw [F1, O.F0_lift i hW hl]
  simp [ha,hb,lower_lift i hW]

theorem local_est (i : ℕ) :
    LocalEstimates N.K₁ P.K₀ P.Kv P.CL P.A P.κ P.κ' P.c (1/8) P.G 6 P.L
      (by decide) e O.S.gbar 0 (O.J i).D (O.J i).M :=
  (P.est e ⟨O.S.sm.range.1,O.S.sm.bms⟩ _ O.S.coupling_range _ _).1

theorem large_g_eq (i : ℕ) : ((P.L:ℝ)^e : ℝ) * (O.x i).g = (O.space.gL (O.realState i) : ℂ) := by
  rw [FSp.gL, Complex.ofReal_mul, O.xg]
  have hd : 3-4*O.space.dφ = e := by change 3-4*scalingDimension e = e; unfold scalingDimension; ring
  rw [hd]
  rfl

theorem rcoef_eq (i : ℕ) :
    stepRCoef P.L e (O.D i) (O.law i) (O.x i) =
      fun X => extractR (O.law i) (fun z => restrictSmooth O.S.rg.σ O.S.rg.hσ X z)
        ((O.x i).R X) ((O.realState i).g : ℂ) ((O.realState i).μ : ℂ) (O.space.ct (O.D i)) := by
  have hd : -(3-e)/2 = -(2 * O.space.dφ) := by
    change -(3-e)/2 = -(2 * scalingDimension e)
    unfold scalingDimension
    ring
  unfold stepRCoef
  rw [hd,O.xg,O.xm]
  rfl

theorem f0_eq (i : ℕ) (W : Finset Blk) (l : Blk) :
    stepF₀ P.L e (O.D i) (O.law i) (O.x i) W l = (O.f0 i W l : ℂ) := by
  rw [stepF₀, O.large_g_eq, O.rcoef_eq]
  exact extractF₀_ofReal O.S.par P.odd (O.law i) id (O.realState i) (O.D i)
    (O.x i).R (O.real_R i) W l

theorem f1_eq (i : ℕ) (W : Finset Blk) {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    stepF₁ P.L e (O.D i) (O.law i) (O.x i) W l
      (restrictSmooth O.S.par.σ O.S.rg.hσ {l} (O.scale 1 φ)) =
      ((O.fx i W l φ - O.f0 i W l : ℝ) : ℂ) := by
  unfold stepF₁
  erw [O.large_g_eq,O.rcoef_eq]
  exact extractF₁_ofReal O.S.par P.odd (O.law i) id (O.realState i) (O.D i)
    (O.x i).R rfl (O.real_R i) W hl φ

theorem new_couplings (i : ℕ) :
    nextCouplings P.L (scalingDimension e) (O.D i) (O.x i).g (O.x i).m
      (stepRCoef P.L e (O.D i) (O.law i) (O.x i)) =
      ((O.gk (i+1) : ℂ),(O.μk (i+1) : ℂ)) := by
  rw [← O.xg (i+1), ← O.xm (i+1), O.step]
  have hd : -(3-e)/2 = -(2 * O.S.rg.d) := by
    change -(3-e)/2 = -(2 * scalingDimension e)
    unfold scalingDimension
    ring
  unfold stepRCoef
  rw [hd]
  rfl

theorem coarse_eq (i : ℕ) {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    coarsePotential P.L e (O.D i) (O.x i).g (O.x i).m
      (restrictSmooth O.S.par.σ O.S.rg.hσ {l} (O.scale 1 φ)) =
    ((∑ x ∈ kids P.L {l}, O.fineT i x φ : ℝ) : ℂ) := by
  unfold coarsePotential
  rw [O.fineT_sum i hl, O.xg, O.xm, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have h := potential_restrictSmooth O.S.par P.odd O.S.rg.hσ (X := {l}) (j := 1)
    (by simpa using hl) φ (O.largeG i) (O.largeM i) ((O.D i).Cp 0)
  rw [sum_singleton] at h
  exact h

theorem flow_one (i : ℕ) {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    O.fineV (i+1) l φ = ∑ x ∈ kids P.L {l}, O.fineT i x φ -
      ∑ W ∈ sm P.L l, (O.fx i W l φ - O.f0 i W l) := by
  have h := potential_nextCouplings (O.local_est i) P.odd (O.x i) (O.adm i) hl
    (restrictSmooth O.S.par.σ O.S.rg.hσ {l} (O.scale 1 φ))
  dsimp only at h
  have hV := potential_restrictSmooth O.S.par P.odd O.S.rg.hσ (X := {l}) (j := 1)
    (by simpa using hl) φ (O.gk (i+1)) (O.μk (i+1)) ((O.D i).Cp 0)
  rw [sum_singleton] at hV
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
  erw [O.new_couplings i, hV, O.coarse_eq i hl] at h
  erw [Complex.ofReal_sum, sum_congr (rfl : sm P.L l = sm P.L l) (fun W _ => O.f1_eq i W hl φ)] at h
  rw [O.cp] at h
  exact h

theorem leveled_small {l : Blk} (hl : l.lev = 1) {W : Finset Blk} (hW : W ∈ sm P.L l) :
    ∀ x ∈ W, x.lev = 1 := by
  intro x hx
  exact (nb_lev (Z := {l}) (by simpa using hl)) x ((mem_SmA.mp (mem_filter.mp hW).1).1 hx)

theorem flow (l : Blk) (hl : 1 ≤ l.lev) (φ : Sm) :
    O.V l φ = ∑ x ∈ kids P.L {l}, O.Vt x φ - ∑ W ∈ sm P.L l, O.F1 W l φ := by
  obtain ⟨i,l,rfl,hl'⟩ : ∃ (i : ℕ) (a : Blk), l = liftB i a ∧ a.lev = 1 :=
    ⟨l.lev-1,blockAtLayer 1 l,Blk.ext (by change l.lev = l.lev-1+1; omega) rfl,rfl⟩
  have hin : (liftB i l).lev = i+1 := by simp [liftB,hl']
  have hl₀ (x : Blk) (hx : x ∈ kids P.L {l}) : x.lev = 0 := by
    have he := congrArg Blk.lev ((Bulk.kids_one P.odd hl').1 hx)
    simp only [up,hl'] at he
    omega
  have he : O.V (liftB i l) φ = O.fineV (i+1) l (O.scale i φ) := by
    unfold V fineV space
    rw [hin,loc_lift]
  have hkid : kids P.L {liftB i l} = liftX i (kids P.L {l}) := by
    rw [← image_singleton (f := liftB i)]
    exact kids_map i _ (by simpa using hl')
  rw [he, O.flow_one i hl', hkid, sm_map P.odd.pos, sum_image (inj i).injOn, sum_image (injX i).injOn]
  exact congrArg₂ (· - ·) (sum_congr rfl fun x hx => (O.Vt_lift i (hl₀ x hx) φ).symm)
    (sum_congr rfl fun W hW => (O.F1_lift i (leveled_small hl' hW) hl' φ).symm)

end
end ConformalPhi4.BMS.Orbit
