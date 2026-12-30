import ConformalQFT.WightmanDelay

/-! Removing the strictly increasing heights before removing the
common height of the spacelike pair gives the ordinary field vector. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1200000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {s t : ℝ} {K : Set (Sites n)}

def delayed (V : Word → H) (s : ℝ) (z : Points n) := packet V (z+delay n s)

lemma delay_window (hK : IsCompact K) :
    ∃ R : ℝ, 32 ≤ R ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ K,
      stagger s t x ∈ window n (R/t) := by
  let f (p : ℝ × ℝ × Sites n) := verticalPoint p.2+delay n p.1
  have hf : Continuous f := (verticalPoint_cont.comp continuous_snd).add
    ((delay_cont n).comp continuous_fst)
  have hk : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ K) := isCompact_Icc.prod (isCompact_Icc.prod hK)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  let R := 33 + |B|
  have hR : 32 ≤ R := by unfold R; linarith [abs_nonneg B]
  refine ⟨R,hR,fun s hs t ht x hx => ⟨?_,fun i => ?_⟩⟩
  · refine buffer_mono ?_ (stagger_buffer hs.1 ht.1 x)
    rw [div_div_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith [ht.1]
  have h := hB (s,t,x) ⟨hs,Ioc_subset_Icc_self ht,hx⟩
  exact ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans h)).trans_lt
    ((show B < R by unfold R; linarith [le_abs_self B]).trans_le (le_div_self (by linarith) ht.1 ht.2))

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma delay_control (hK : IsCompact K) :
    ∃ C, ∀ s ∈ Icc (0:ℝ) 1, controlled (delayed V s) K (degree n) C := by
  obtain ⟨R,hR,h⟩ := delay_window hK
  refine ⟨pointConst ν n*R^degree n,fun s hs t ht x hx => ⟨?_,?_⟩⟩
  · exact (packet_analytic hi hc he hv hd _ _ (stagger_mem hs.1 ht.1 x)).comp
      (f := fun z => z+delay n s) (x := plane (height t) x) (analyticAt_id.add analyticAt_const)
  have hp := ht.1
  have hb := packet_bound hi hc he hv hd ((one_le_div hp).mpr (by linarith [ht.2]))
    (h s hs t ht x hx)
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ t^degree n)).trans_eq ?_
  rw [div_pow]
  field_simp

lemma delay_integrable (hK : IsCompact K) (f : PatchTest K) (hs : 0 ≤ s) (ht : 0 < t) :
    Integrable (fun x => f.val x • packet V (stagger s t x)) := by
  refine compact_pairing (patch_compact hK f) fun x _ => ?_
  exact (packet_analytic hi hc he hv hd _ _ (stagger_mem hs ht x)).continuousAt.comp
    (f := stagger s t) ((plane_continuous _).add continuous_const).continuousAt

lemma delay_inner_limit (hK : IsCompact K) (f : PatchTest K) (hs : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun t => ∫ x, f.val x • packet V (stagger s t x)) (𝓝[>] 0)
      (𝓝 (patchLimit (delayed V s) f)) := by
  obtain ⟨C,hC⟩ := delay_control hi hc hv he hd hK
  exact patch_limit hK (hC _ (Ioc_subset_Icc_self hs)) f

lemma delay_outer_limit (hK : IsCompact K) (f : PatchTest K) :
    Tendsto (fun s => patchLimit (delayed V s) f) (𝓝[>] 0) (𝓝 (boundary V f.val)) := by
  obtain ⟨C,hC⟩ := delay_control hi hc hv he hd hK
  have h₀ : patchLimit (delayed V 0) f = boundary V f.val := by
    unfold patchLimit patchValue pairAt delayed boundary rayIntegral raised
    simp only [delay_zero,add_zero]
  rw [← h₀]
  refine patch_exchange (G := delayed V) hK (hC 0 (left_mem_Icc.mpr zero_le_one))
    (Jet.near.mono fun _ hs => hC _ (Ioc_subset_Icc_self hs)) ?_ f
  intro t ht g
  refine (compact_value_limit (G := fun s x => packet V (stagger s t x)) hK ?_ g).tendsto.mono_left
    nhdsWithin_le_nhds
  intro x _
  let P (q : ℝ × Sites n) := stagger q.1 t q.2
  have hp : Continuous P := ((plane_continuous _).comp continuous_snd).add
    ((delay_cont n).comp continuous_fst)
  have hm : P (0,x) ∈ buffer n 0 := stagger_mem le_rfl ht.1 x
  filter_upwards [(hp.tendsto (0,x)).eventually ((buffer_open _ _).mem_nhds hm)] with q hq
  exact (packet_analytic hi hc he hv hd _ _ hq).continuousAt.comp (f := P) hp.continuousAt

end
end ConformalQFT.Spacetime.Wick
