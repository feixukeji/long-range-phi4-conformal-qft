import ConformalPhi4.BMS.CubicIdentify
import ConformalPhi4.BMS.CubicBounds

/-! 附录 A，辅助复路径之差的三阶项。保留两条路径共同的所有低阶项，
只计算来自余项及其投影的差。 -/
open MeasureTheory Finset
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical Cubic Extraction
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- 路径差减去三次单插入项后，在原点为 `O(z⁴)`。 -/
theorem cubic_vanish {n σ L : ℕ} {hσ : 2 ≤ σ} {K₁ K Kᵥ C A κ κ' c G ε d δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    (hn : 9 ≤ n) (hs : 4 ≤ σ) (ho : Odd L) (hl : 180 ≤ L)
    (h₁ : 0 < K₁) (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) (hc : 0 < c)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d 0 D M)
    (hδ : δ ∈ Set.Icc (0:ℝ) (1/6)) (u : StepInput σ hσ)
    (hu : InStepRange n L A A κ c ε d δ η u) (Z : Finset Blk) (hz : IsPoly L 1 Z)
    (φ : Field σ hσ Z) :
    Vanish 3 (fun z => path L ho ε D.cov M.P u z Z φ -
      path L ho ε D.cov M.P (bareR u) z Z φ - z^3 * linearPart L ho ε D.cov M.P u Z φ) := by
  let α := fluctuationStrength L ε κ'
  let Λ := kids L (nb Z)
  let w := bg ho ε D.cov u φ
  let fine (x : Blk) := up (L := L) x ∈ Z
  let pull := fun x (hx : fine x) => shrinkField ho (scalingDimension ε) (X := {x})
    (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ
  let k := fun (v : StepInput σ hσ) (z : ℂ) (X : Finset Blk) (ζ : Sm) =>
    if h : ∀ x ∈ X, fine x then activity L ε D.cov v z X (restrictSmooth σ hσ X ζ)
      (shrinkField ho (scalingDimension ε) h φ) else 0
  let p := fun z x (ζ : Sm) => if hx : fine x then single u.g u.m (D.cov.C 0) (ctAt L ε D.cov)
      z (restrictSmooth σ hσ {x} ζ) (pull x hx) else 0
  let F := fun (v : StepInput σ hσ) (z : ℂ) W l => if h : l ∈ Z then
    counter L ε D.cov M.P v z W (restrictField (singleton_subset_iff.mpr h) φ) else 0
  let E := fun (v : StepInput σ hσ) z l => ∑ W ∈ sm L l, vacuum L ε D.cov M.P v z W l
  have hi (X : Finset Blk) (hx : ∀ x ∈ X, x.lev = 0) :
      Integrable (regulator σ hσ κ α X) M.P := by
    exact (regulator_bound h₁ (by positivity : 0 < 3*κ) (by linarith)
      (show κ' ∈ Set.Ioc 0 (3*κ) from ⟨hk'.1,by linarith [hk'.2]⟩) (by omega)
      he.1 M hx (0 : Field σ hσ X)).2.1
  have hk₁ (X : Finset Blk) : Twin (regulator σ hσ κ α X)
      (fun z => k u z X) (fun z => k (bareR u) z X) (insertR ho ε u φ X) := by
    by_cases hx : ∀ x ∈ X, fine x
    · unfold fine at hx
      unfold insertR
      simp only [k,fine,dif_pos hx]
      exact activity_twin hs ho ha hk hk' he hd H hδ hu hn hc
        (shrinkField ho (scalingDimension ε) hx φ)
    · unfold fine at hx
      unfold insertR
      simp only [k,fine,dif_neg hx]
      exact Twin.zero _
  have hp (l : Blk) : Twin (regulator σ hσ κ α {l}) (fun z => p z l) (fun z => p z l) 0 := by
    by_cases hx : fine l
    · simp only [p,dif_pos hx]
      exact Twin.same (single_dom hs ho hk hk' he H hδ hu l (pull l hx)) (by simp [single])
    · simp only [p,dif_neg hx]
      exact Twin.zero _
  have hZ : Z ∈ polys (Λ.image (up (L := L))) := by
    unfold Λ
    rw [image_kids ho (i := 0) (nb_lev hz.2)]
    exact mem_polys.mpr ⟨self_nb _,hz.1.1⟩
  have hf := fluct_pair ho hz.2 w hk₁ hp hi
  have h := extract_pair L (blockedWeight L Λ w)
    (K := fun z => fluctStep L M.P Λ w (k u z) (p z))
    (K' := fun z => fluctStep L M.P Λ w (k (bareR u) z) (p z))
    (k := firstSum L Λ M.P w (insertR ho ε u φ)) hf
    (F := F u) (F' := F (bareR u)) (f := subtractR L ε D.cov M.P u φ)
    (counter_pair φ) (E := E u) (E' := E (bareR u)) (e := vacR L ε D.cov M.P u)
    (vacuum_pair L ε D.cov M.P u) hZ
  have hid := identify (D := D.cov) (μ := M.P) (ε := ε) ho hz hu.support φ
  change firstSum L Λ M.P w (insertR ho ε u φ) Z -
    Extraction.wt (blockedWeight L Λ w) Z * (if Z ∈ SmA L (Λ.image (up (L := L))) then
      ∑ i ∈ Z, subtractR L ε D.cov M.P u φ Z i else 0) = _ at hid
  rw [hid] at h
  have h₀ : (fun z => path L ho ε D.cov M.P u z Z φ) =
      (fun z => finiteStep L M.P (nb Z) w (k u z) (p z) (F u z) (E u z) Z) := by
    funext z
    simp only [path,if_pos hz]
    rfl
  have h₁' : (fun z => path L ho ε D.cov M.P (bareR u) z Z φ) =
      (fun z => finiteStep L M.P (nb Z) w (k (bareR u) z) (p z) (F (bareR u) z) (E (bareR u) z) Z) := by
    funext z
    simp only [path,if_pos hz]
    rfl
  have him : Λ.image (up (L := L)) = nb Z := image_kids ho (i := 0) (nb_lev hz.2)
  rw [him] at h
  simp only [congrFun h₀,congrFun h₁',finiteStep,image_kids ho (i := 0) (nb_lev hz.2)]
  exact h.vanish

end
end ConformalPhi4.BMS.Order.Interpolation
