import ConformalPhi4.BMSRealCoefficients

/-! 实活动度在规范场限制上的一步识别。 -/

open Finset MeasureTheory

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

private theorem finiteStep_ofReal_local {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (hL : Odd L) (M : Measure Ω) {Z : Finset Blk} (hZ : ∀ l ∈ Z, l.lev = 1)
    (v v' : Blk → ℝ) (K K' : Finset Blk → Ω → ℝ) (p p' : Blk → Ω → ℝ)
    (F F' : Finset Blk → Blk → ℝ) (E E' : Blk → ℝ)
    (hv : ∀ x, up (L := L) x ∈ Z → v x = v' x)
    (hK : ∀ X, (∀ x ∈ X, up (L := L) x ∈ Z) → K X = K' X)
    (hp : ∀ x, up (L := L) x ∈ Z → p x = p' x)
    (hF : ∀ W l, l ∈ Z → F W l = F' W l)
    (hE : ∀ l ∈ Z, E l = E' l) :
    finiteStep L M (nb Z) (fun x => (v x : ℂ)) (fun X ω => (K X ω : ℂ))
      (fun x ω => (p x ω : ℂ)) (fun W l => (F W l : ℂ)) (fun l => (E l : ℂ)) Z =
    finiteStep L M (nb Z) (fun x => (v' x : ℂ)) (fun X ω => (K' X ω : ℂ))
      (fun x ω => (p' x ω : ℂ)) (fun W l => (F' W l : ℂ)) (fun l => (E' l : ℂ)) Z := by
  classical
  rw [finiteStep_ofReal, finiteStep_ofReal]
  have hprod : (∏ l ∈ Z, Real.exp (E l)) = ∏ l ∈ Z, Real.exp (E' l) :=
    prod_congr rfl fun l hl => congrArg Real.exp (hE l hl)
  rw [hprod]
  congr 2
  let q := up (L := L)
  let A := kids L (nb Z)
  let S := SmA L (nb Z)
  let I := fun a : Ω → ℝ => ∫ ω, a ω ∂M
  let f := fun W l => Real.exp (F W l)
  let f' := fun W l => Real.exp (F' W l)
  let fi := fun W l => Real.exp (-F W l)
  let fi' := fun W l => Real.exp (-F' W l)
  have h : Step.AgreeF q q A A S S Z I I v v' K K' p p' f f' fi fi' 0 0 0 0 := by
    have hA := nb_lev hZ
    refine ⟨agree_nb hL hA hA (self_nb Z) (self_nb Z), fun x _ => hv x,
      ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro Y Q hY hQ
      rw [prod_congr rfl (fun X hX => hK X fun x hx => (hY X hX x hx).2),
        prod_congr rfl (fun x hx => hp x (hQ x hx).2)]
    · intro W _ l hl
      exact congrArg Real.exp (hF W l hl)
    · intro W _ l hl
      exact congrArg (fun x => Real.exp (-x)) (hF W l hl)
    · intro l hl
      unfold Extraction.newW Step.vL Extraction.wt
      congr 1
      · refine prod_congr rfl fun x hx => hv x ?_
        change q x ∈ Z
        rwa [(mem_filter.1 hx).2]
      · exact prod_congr rfl fun W _ => congrArg Real.exp (hF W l hl)
  exact h.K₂_eq

private theorem lv_zero (P : CPar) (L : ℕ) (φ : Sm) : lv P L 0 φ = φ := by
  ext y
  simp [lv_apply]

/-- B12 的粗活动度在规范光滑场上等于实值的 OneStep.Kn。 -/
theorem concreteK_ofReal {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (P : CPar) (hσ : 2 ≤ P.σ) (hL : Odd L) (M : Measure Ω) (ζ : Ω → Sm)
    (U : Ust Sm) (D : Cov) (w : WeightedKernels) (R : ∀ X : Finset Blk, Field P.σ hσ X → ℂ)
    (hR : ∀ X (φ : Sm), R X (restrictSmooth P.σ hσ X φ) = (U.R X φ : ℂ))
    (h₁ : w.rep 0 =ᵐ[volume] fun z => (U.w1 (WithLp.ofLp z) : ℂ))
    (h₂ : w.rep 1 =ᵐ[volume] fun z => (U.w2 (WithLp.ofLp z) : ℂ))
    (h₃ : w.rep 2 =ᵐ[volume] fun z => (U.w3 (WithLp.ofLp z) : ℂ))
    {Z : Finset Blk} (hZ : IsPoly L 1 Z) (φ : Sm) :
    concreteK L hL P.dφ D M ζ ⟨U.g, U.μ, w, R⟩ Z (restrictSmooth P.σ hσ Z (lv P L 1 φ)) =
      (FSp.Kn (crd P L hL) M ζ U D Z φ : ℂ) := by
  classical
  let S := fsp P L hL
  let T := crd P L hL
  let V x := S.loc x (FSp.cV U.g U.μ (D.C 0))
  let Vt x := S.loc x (FSp.cV U.g U.μ (S.ct D))
  let Kf := S.Kf U D
  let F := FSp.Fx T M ζ U D
  let E := FSp.E0 T M ζ U D
  let v₁ x := if up (L := L) x ∈ Z then Real.exp (-Vt x φ) else 1
  let K₁ X ω := if ∀ x ∈ X, up (L := L) x ∈ Z then Kf X (ζ ω + φ) else 0
  let p₁ x ω := if up (L := L) x ∈ Z then Pfun V Vt (ζ ω) x φ else 0
  let F₁ W l := if l ∈ Z then F W l φ else 0
  let E₁ l := ∑ W ∈ sm L l, FSp.F0 T M ζ U D W l
  have hd : (fsp P L hL).dφ = P.dφ := rfl
  have hlev (x : Blk) (hx : up (L := L) x ∈ Z) : x.lev = 0 := by
    have h := hZ.2 (up (L := L) x) hx
    change x.lev + 1 = 1 at h
    omega
  have hpull {X : Finset Blk} (hX : ∀ x ∈ X, up (L := L) x ∈ Z) :
      shrinkField hL P.dφ hX (restrictSmooth P.σ hσ Z (lv P L 1 φ)) =
        restrictSmooth P.σ hσ X φ := by
    rw [shrinkField_restrictSmooth, unscale_lv P hL]
  have hpot (x : Blk) (hx : up (L := L) x ∈ Z) (a : Sm) (c : ℝ) :
      potential Set.univ (U.g : ℂ) (U.μ : ℂ) c (restrictSmooth P.σ hσ {x} a) =
        (S.loc x (FSp.cV U.g U.μ c) a : ℂ) := by
    have h := potential_restrictSmooth P hL hσ (j := 0) (X := {x})
      (fun y hy => (mem_singleton.1 hy).symm ▸ hlev x hx) a U.g U.μ c
    simpa [lv_zero] using h
  have hKv (X : Finset Blk) (a : Sm) :
      stepInputK L 0 D.C (⟨U.g, U.μ, w, R⟩ : StepInput P.σ hσ) X
        (restrictSmooth P.σ hσ X a) = (Kf X a : ℂ) := by
    have h := localQV_ofReal P (j := 0) hL hσ X ⟨D.C, U.w1, U.w2, U.w3⟩ w h₁ h₂ h₃ U.g U.μ a
    simpa only [stepInputK, FSp.Kf, Kf, S, Complex.ofReal_add, lv_zero, hR] using
      congrArg (fun t : ℂ => t + (U.R X a : ℂ)) h
  have hFzero (W : Finset Blk) (l : Blk) :
      extractF₀ L P.dφ D (((L : ℝ) ^ (3 - 4 * P.dφ) : ℝ) * (U.g : ℂ)) W l
        (fun X => extractR M (fun ω => restrictSmooth P.σ hσ X (ζ ω))
          (R X) (U.g : ℂ) (U.μ : ℂ) ((L : ℝ) ^ (-(2 * P.dφ)) * D.Cp 0)) =
          (FSp.F0 T M ζ U D W l : ℂ) := by
    simpa only [FSp.gL, FSp.ct, Complex.ofReal_mul, T, hd] using extractF₀_ofReal P hL M ζ U D R hR W l
  calc
    _ = finiteStep L M (nb Z) (fun x => (v₁ x : ℂ)) (fun X ω => (K₁ X ω : ℂ))
      (fun x ω => (p₁ x ω : ℂ)) (fun W l => (F₁ W l : ℂ)) (fun l => (E₁ l : ℂ)) Z := by
      unfold concreteK
      dsimp only
      rw [if_pos hZ]
      congr 1
      · funext x
        by_cases hx : up (L := L) x ∈ Z
        · simp only [v₁, if_pos hx, dif_pos hx]
          rw [hpull, hpot x hx, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
          rfl
        · simp [v₁, hx]
      · funext X ω
        by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
        · simp only [K₁, if_pos hx, dif_pos hx]
          rw [hpull, ← map_add, hKv]
        · simp [K₁, hx]
      · funext x ω
        by_cases hx : up (L := L) x ∈ Z
        · simp only [p₁, if_pos hx, dif_pos hx]
          rw [hpull]
          simp only [localP, ← map_add, hpot x hx, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
            ← Complex.ofReal_sub, Pfun, V, Vt, S, FSp.ct, hd]
        · simp [p₁, hx]
      · funext W l
        by_cases hl : l ∈ Z
        · simp only [F₁, if_pos hl, dif_pos hl, restrictField_restrictSmooth]
          have h := extractF₁_ofReal P hL M ζ U D R rfl hR W (hZ.2 l hl) φ
          simp only [FSp.gL, FSp.ct, Complex.ofReal_mul, hd] at h
          rw [h, hFzero, ← Complex.ofReal_add]
          congr 1
          dsimp only [F, T]
          ring
        · simp [F₁, hl]
      · funext l
        simp only [E₁, Complex.ofReal_sum, hFzero, T]
    _ = _ := by
      unfold FSp.Kn
      rw [← finiteStep_nextK L M ζ V Vt F E Kf Z φ]
      apply finiteStep_ofReal_local hL M hZ.2
      · simp +contextual [v₁]
      · simp +contextual [K₁]
      · simp +contextual [p₁]
      · simp +contextual [F₁]
      · intro l hl
        simp [E₁, E, FSp.E0, hZ.2 l hl]

end ConformalPhi4.BMS
