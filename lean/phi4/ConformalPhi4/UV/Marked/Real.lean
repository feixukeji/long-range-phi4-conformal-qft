import ConformalPhi4.UV.Marked.Source
import ConformalPhi4.UV.Comparison

/-! 只用正实插入和两个真实有限体积期望。
先取 n 的门限，再取参考环面大小 q，最后取内部胞腔深度 j。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open BMS Limit DCutoff
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e g m : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
  {D : DCutoff} {t : ℝ → ℝ}

def value (H : Ready W w e) (O : Orbit P e) (n j : ℕ) (f : Test) :=
  lap (law (H.volumeData O) j) (observe P e n f) 1

theorem value_smul (H : Ready W w e) (O : Orbit P e) (n j : ℕ) (f : Test) (a : ℝ) :
    value H O n j (a • f) = lap (law (H.volumeData O) j) (observe P e n f) a := by
  simp only [value,observe_smul,lap,one_mul]

theorem exists_exp (H : Ready W w e) (O : Orbit P e) (n : ℕ) {f : Test}
    (hf : HasCompactSupport f) (a : ℝ) :
    ∀ᶠ j in atTop, fits (law (H.volumeData O) j) (observe P e n f) a := by
  have hc : HasCompactSupport (a • f : Test) := HasCompactSupport.smul_left (f := fun _ => a) hf
  obtain ⟨_,hs⟩ := fU_tst (scalingDimension e) (inv_pos.mpr
    (pow_pos (zero_lt_one.trans P.L1) n)) hc
  have hh := eventually_fits (H.volumeData O) hs (fU_cont ..)
  change ∀ᶠ j in atTop, fits (law (H.volumeData O) j) (observe P e n (a • f)) 1 at hh
  simpa only [fits,observe_smul,one_mul] using hh

def Bounded (H : Ready W w e) (O : Orbit P e) :=
  ∀ R M : ℝ, 0 ≤ M → ∃ B ≥ (0:ℝ), ∀ n : ℕ, ∀ f : Test, BoundedTest R M f →
    ∀ᶠ j in atTop, value H O n j ((2:ℝ) • f) + value H O n j ((-2:ℝ) • f) ≤ B

theorem Bounded.exponential (h : Bounded H O) : Exponential H O := by
  intro R M hm
  obtain ⟨B,hB,h⟩ := h R M hm
  refine ⟨B,hB,fun n f hf => ?_⟩
  filter_upwards [h n f hf,exists_exp H O n hf.compact 2,exists_exp H O n hf.compact (-2)]
    with j hj h₁ h₂
  rw [value_smul,value_smul] at hj
  exact ⟨h₁,h₂,hj⟩

def Compare (H : Ready W w e) (O : Orbit P e) (D : DCutoff) (g m : ℝ) :=
  ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ᶠ q : ℕ in atTop, ∀ μ, D.IsCut (scalingDimension e) g m P.L n n q μ →
      ∀ᶠ j : ℕ in atTop, |value H O n j f - Abstract.lap μ f| ≤ δ

theorem Compare.finite (h : Compare H O D g m) (hg : 0 < g) (hb : Exponential H O) :
    FiniteComparison H O D g m := by
  intro f hf δ hd
  obtain ⟨R,M,hm⟩ := boundedTest_of_compact hf
  obtain ⟨B,_,hB⟩ := hb R M hm.2.1
  obtain ⟨S,η,hη,hs⟩ := finite_probe (E := Sm) (F := Field R3) B hd
  have hc (a : ℝ) : HasCompactSupport (a • f : Test) :=
    HasCompactSupport.smul_left (f := fun _ => a) hf
  have ha := (eventually_all_finset S).mpr (fun a _ => h _ (hc a) η hη)
  filter_upwards [ha] with n hn
  filter_upwards [(eventually_all_finset S).mpr hn] with q hq μ hμ
  have hp : IsProbabilityMeasure μ := by
    obtain ⟨_,_,_,_,_,_,hu,_⟩ := hμ
    exact hu
  obtain ⟨γ,hγ⟩ := D.exists_gaussian (scalingDimension e) P.odd.pos (n+n) q
  filter_upwards [hB n f hm,(eventually_all_finset S).mpr (fun a _ => exists_exp H O n hf a),
    (eventually_all_finset S).mpr (fun a haa => hq a haa μ hμ)] with j hj hi hj'
  have he : char μ f = fourier μ (fun φ : Field R3 => φ f) := by
    simp only [char,fourier,phase,mul_comm Complex.I]
  rw [level_eq H O n j hf,he]
  refine hs _ _ _ _ (observe_meas _ _ _ hf) (FieldBorel.cont_ev f).measurable hj.2.2 ?_
  intro a hx
  have ht := (Volume.cut_laplace P.odd.pos hg hμ hγ (hc a)).1
  refine ⟨hi a hx,?_,?_⟩
  · simpa only [fits,map_smul,smul_eq_mul] using ht
  simpa only [value_smul,lap,Abstract.lap,map_smul,smul_eq_mul] using hj' a hx

end
end ConformalPhi4.Flow.FC.UV.Marked
