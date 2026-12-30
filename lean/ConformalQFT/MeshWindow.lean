import ConformalQFT.MeshCenters

/-! Choice of the interval of bare couplings for the moving reference
sequence. The interval can be shrunk before the epsilon threshold. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC Shell
open scoped Real FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1300000

def reference (F : ℝ → ℝ) (L ε : ℝ) := Moving.center (drift F L ε) (fixed F L ε)
def weight (F : ℝ → ℝ) (L ε g : ℝ) (k : ℕ) :=
  ε * reference F L ε g k / fixed F L ε

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {D : DCutoff} {t : ℝ → ℝ}
    (hpos : ∀ x, 0 ≤ B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hd : UV.Shape D t) (ρ : Mollifier R3)
    {L ε g G : ℝ}

lemma small_power (hl : 1 < L) : ∀ᶠ ε in 𝓝[>] (0:ℝ), L^ε ≤ 2 := by
  have h := (Real.continuousAt_const_rpow (b := (0:ℝ)) (zero_lt_one.trans hl).ne').tendsto
  rw [Real.rpow_zero] at h
  exact (h.mono_left nhdsWithin_le_nhds).eventually_le_const one_lt_two

include hpos hB hF hn hd ρ in
theorem window :
    ∃ K > (0:ℝ), ∀ L > (1:ℝ), ∃ G₀ > (0:ℝ), ∀ G ∈ Ioc 0 G₀,
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let a := drift F L ε
      let b := fixed F L ε
      Real.log L / K ≤ a ∧ a ≤ 4*K*Real.log L ∧ a*G ≤ 1/4 ∧
      b ∈ Ioo (0:ℝ) (G/2) ∧ 1+a*b = L^ε ∧
      (ε/(4*K) ≤ b ∧ b ≤ 2*K*ε) ∧
      (∃ ht : 0 < t ε, UV.Normalized (UV.bump D (t ε) ht) (dim ε) ∧
       |b - (UV.bump D (t ε) ht).center L ε| ≤ 1/32 * ε^(3/2:ℝ)) ∧
      ∀ g ∈ Ioo 0 G, Tendsto (reference F L ε g) atTop (𝓝 b) ∧
        Tendsto (weight F L ε g) atTop (𝓝 ε) ∧
        ∀ k, reference F L ε g k ∈ Ioo 0 G ∧
          reference F L ε g k / (2*K) ≤ weight F L ε g k ∧
          weight F L ε g k ≤ 4*K * reference F L ε g k := by
  obtain ⟨K,hK,C,_,hc⟩ := center_bounds hpos hB hF hn hd ρ
  refine ⟨K,hK,fun L hl => ?_⟩
  have hp := zero_lt_one.trans hl
  have hh := Real.log_pos hl
  let A := 4*K*Real.log L
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(1/4)/A,by positivity, fun G hG => ?_⟩
  have hg := hG.1
  filter_upwards [hc,small_power hl,Flow.ev_pow (32*C) (1/2) (by norm_num),
    Ioc_mem_nhdsGT (show 0 < G/(8*K) by positivity)] with ε hε hq hc' he
  intro a b
  have he' := he.1
  obtain ⟨ht,hno,heq⟩ := hε
  obtain ⟨⟨hlo,hhi⟩,hb,herr⟩ := heq L hl hq
  have ha : Real.log L / K ≤ a := hlo.trans
    (le_mul_of_one_le_left ((div_pos hh hK).le.trans hlo) (Real.one_le_rpow hl.le (by positivity)))
  have ha' : a ≤ A := by
    unfold a drift A
    rw [mul_comm (2:ℝ) ε,Real.rpow_mul hp.le,Real.rpow_two,mul_assoc (4:ℝ)]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hq 2).trans (by norm_num)) hhi
      ((div_pos hh hK).le.trans hlo) (by norm_num)
  have hap := (div_pos hh hK).trans_le ha
  have hag : a*G ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right ha' hg.le).trans (by
      rw [mul_comm]; exact (le_div_iff₀ hA).mp hG.2)
  have hbp : 0 < b := (div_pos he' (by positivity)).trans_le hb.1
  have hbg : b < G/2 := hb.2.trans_lt (by
    linarith [(le_div_iff₀ (show 0 < 8*K by positivity)).mp he.2])
  have hbe : 1+a*b = L^ε := by
    change 1+a*((L^ε-1)/a) = _
    rw [mul_div_cancel₀ _ hap.ne',add_sub_cancel]
  refine ⟨ha,ha',hag,⟨hbp,hbg⟩,hbe,hb,⟨ht,hno,herr.trans ?_⟩,fun g h => ?_⟩
  · rw [show C*ε^2 = C*ε^(1/2:ℝ)*ε^(3/2:ℝ) by
      rw [mul_assoc,← Real.rpow_add he']; norm_num [Real.rpow_two]]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hbG : b ∈ Ioo 0 G := ⟨hbp,hbg.trans (half_lt_self hg)⟩
  have htend := (Moving.center_limit hap hbG hag h).2.1
  refine ⟨htend,?_,fun k => ?_⟩
  · have hw := (htend.const_mul ε).div_const b
    rwa [mul_div_cancel_right₀ _ hbp.ne'] at hw
  have hm := Moving.center_mem hap hbG hag h k
  let x := reference F L ε g k
  have hx : 0 < x := hm.1
  refine ⟨hm,?_,?_⟩
  · change x / (2*K) ≤ ε*x/b
    rw [div_le_div_iff₀ (by positivity) hbp]
    exact (mul_le_mul_of_nonneg_left hb.2 hx.le).trans_eq (by ring)
  · change ε*x/b ≤ 4*K*x
    rw [div_le_iff₀ hbp]
    have hl' := (div_le_iff₀ (show 0 < 4*K by positivity)).mp hb.1
    exact (mul_le_mul_of_nonneg_right hl' hx.le).trans_eq (by ring)

end
end ConformalQFT.Lattice.Mesh
