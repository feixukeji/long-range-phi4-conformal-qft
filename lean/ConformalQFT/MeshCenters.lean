import ConformalQFT.MeshCoefficients
import ConformalQFT.ShellDrift
import ConformalQFT.MovingCenter

/-! Uniform logarithmic coefficient bounds and comparison of the two
quartic centers. The constants are chosen before the blocking factor. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC Shell
open scoped Real FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1600000

def coefficient (F : ℝ → ℝ) (L ε : ℝ) :=
  36 * ∫ x, limitAdded F (power ε) L 2 x

def drift (F : ℝ → ℝ) (L ε : ℝ) := L^(2*ε) * coefficient F L ε
def fixed (F : ℝ → ℝ) (L ε : ℝ) := (L^ε-1) / drift F L ε

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {ε L : ℝ}
    (hpos : ∀ x, 0 ≤ B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

lemma power_interval (he : ε ∈ Ioc (0:ℝ) (1/5)) : power ε ∈ Ioc (3/4:ℝ) (4/5) := by
  unfold power
  constructor <;> linarith [he.1,he.2]

include hB hF hn in
theorem coefficient_sum {l : ℕ} (hl : 1 < l) :
    ∃ C > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) (1/5),
      (∀ k, |a₂ F (power ε) l k - coefficient F l ε| ≤ C * spacing l k) ∧
        Summable (fun k => |a₂ F (power ε) l k - coefficient F l ε|) := by
  obtain ⟨C,hC,h⟩ := integral_comparison hB hF hn hl.le 2
  have hp : (1:ℝ) < l := by exact_mod_cast hl
  refine ⟨36*C,by positivity,fun ε he => ?_⟩
  have hi (k) : |a₂ F (power ε) l k - coefficient F l ε| ≤ 36*C * spacing l k := by
    rw [a₂,coefficient,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ (power_interval he) k) (by norm_num)
  refine ⟨hi,Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hi ?_⟩
  simpa only [spacing,inv_pow] using
    (summable_geometric_of_lt_one (by positivity : 0 ≤ (l:ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp)).mul_left (36*C)

private lemma ratio_error {K C a b : ℝ} (hk : 0 < K) (hC : 0 < C) (he : 0 < ε)
    (hl : 1 < L) (hq : L^ε ≤ 2) (hs : 2*K*C*ε ≤ 1) (hs' : C*ε ≤ K)
    (hb : Real.log L / K ≤ b ∧ b ≤ K * Real.log L)
    (heq : |a-b| ≤ C * (ε * Real.log L)) :
    let x := (L^ε-1)/(L^(2*ε)*a)
    let y := (L^ε-1)/(L^(2*ε)*b)
    (Real.log L / (2*K) ≤ a ∧ a ≤ 2*K * Real.log L) ∧
    (ε/(4*(2*K)) ≤ x ∧ x ≤ 2*(2*K)*ε) ∧ |x-y| ≤ 4*K^2*C*ε^2 := by
  intro x y
  have hl' := Real.log_pos hl
  have h₁ : C * ε ≤ 1/(2*K) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have ha : Real.log L / (2*K) ≤ a ∧ a ≤ 2*K * Real.log L := by
    constructor
    · have h₂ : C * ε * Real.log L ≤ Real.log L/(2*K) := by
        simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right h₁ hl'.le
      rw [show Real.log L/(2*K) = (Real.log L/K)/2 by field_simp] at h₂ ⊢
      linarith [(abs_le.mp heq).1,hb.1]
    · linarith [(abs_le.mp heq).2,hb.2,mul_le_mul_of_nonneg_right hs' hl'.le]
  have hxa := reference_coupling_bounds hl he (by positivity) ha.1 ha.2 hq
  have hyb := reference_coupling_bounds hl he hk hb.1 hb.2 hq
  have hy : 0 < y := (div_pos he (by positivity)).trans_le hyb.1
  have hap := (div_pos hl' (by positivity)).trans_le ha.1
  have hbp := (div_pos hl' hk).trans_le hb.1
  have hq' := zero_lt_one.trans hl
  have hw := Real.rpow_pos_of_pos hq' (2*ε)
  have hh : x-y = y*(b-a)/a := by unfold x y; field_simp
  refine ⟨ha,hxa,?_⟩
  rw [hh,abs_div,abs_mul,abs_of_pos hy,abs_sub_comm b,abs_of_pos hap,div_le_iff₀ hap]
  refine (mul_le_mul hyb.2 heq (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha.1 (by positivity : 0 ≤ 4*K^2*C*ε^2))
  exact le_of_eq (by field_simp; ring)

include hpos hB hF hn in
theorem center_bounds {D : DCutoff} {t : ℝ → ℝ} (hd : UV.Shape D t) (ρ : Mollifier R3) :
    ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ ht : 0 < t ε, UV.Normalized (UV.bump D (t ε) ht) (dim ε) ∧
      ∀ L > (1:ℝ), L^ε ≤ 2 →
        (Real.log L / K ≤ coefficient F L ε ∧ coefficient F L ε ≤ K * Real.log L) ∧
        (ε/(4*K) ≤ fixed F L ε ∧ fixed F L ε ≤ 2*K*ε) ∧
        |fixed F L ε - (UV.bump D (t ε) ht).center L ε| ≤ C*ε^2 := by
  obtain ⟨N,_,hN⟩ := hd.noise ρ
  obtain ⟨_,_,T,ht⟩ := hd.amplitude
  obtain ⟨C,hC,h⟩ := coefficient_error F D T hn
  let K := N.Kr
  have hk : 0 < K := N.krp
  refine ⟨2*K,by positivity,4*K^2*C,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/5),
    Flow.ev_pow (2*K*C) 1 one_pos,Flow.ev_pow (C/K) 1 one_pos] with ε he hs hs'
  rw [Real.rpow_one] at hs hs'
  rw [div_mul_eq_mul_div,div_le_iff₀ hk,one_mul] at hs'
  obtain ⟨ht',hp,hno⟩ := ht ε he
  refine ⟨hp,hno,fun L hl hq => ?_⟩
  have hpL := zero_lt_one.trans hl
  have heL : ε * Real.log L ≤ 1 := by
    rw [← Real.log_rpow hpL]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpL ε)]
  have hr := hN ε he hp L ε hl.le he.1.le (he.2.trans (by norm_num)) heL
  refine ratio_error hk hC he.1 hl hq hs hs' hr ?_
  have hi := power_interval he
  obtain ⟨u,_,hz,_,hu⟩ := profile_shape hpos hB hF
    (show power ε ∈ Ioo (1/2:ℝ) 1 from ⟨by linarith [hi.1],by linarith [hi.2]⟩)
  have hd' : UV.Normalized (UV.bump D (t ε) hp) ((3-2*power ε)/2) := by
    rw [show (3-2*power ε)/2 = BMS.scalingDimension ε by
      unfold power BMS.scalingDimension; ring]
    exact hno
  have ha := h _ hi L hl.le u hu hz _ ht'.2 hp hd'
  rw [show 4*power ε-3 = ε by unfold power; ring,← limitAdded_reference ⟨hi.1.le,hi.2⟩ hu] at ha
  exact ha

end
end ConformalQFT.Lattice.Mesh
