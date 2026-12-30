import ConformalQFT.WightmanPointBound

/-! Holomorphic vacuum product vectors at points of the forward tube.
The Euclidean Gram formula identifies their real slice and Vitali's
theorem propagates strong convergence along each transverse line. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1200000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {R : ℝ} {z : Points n} {x : Sites n} {y : Sites m}

def packet (V : Word → H) (z : Points n) := limUnder atTop (fun k => approxPoint V k z)

lemma packet_real (V : Word → H) (x : Sites n) : packet V (rotate x) = point V x := rfl

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
include hi hc he hv

lemma packet_inner (hx : x ∈ euclideanBuffer n 0) (hy : y ∈ euclideanBuffer m 0) :
    ⟪packet V (rotate x),packet V (rotate y)⟫_ℂ = gramAt S x y :=
  point_inner hi hc he hv hx hy

lemma packet_empty (z : Points 0) : packet V z = V emptyWord := by
  have h : Tendsto (fun k => approxPoint V k z) atTop (𝓝 (V emptyWord)) :=
    tendsto_const_nhds.congr fun k => (insertions_empty hi hc he hv (step_pos k) one_pos _ z).symm
  exact h.limUnder_eq

variable (hd : Δ ≤ 1)
include hd

lemma packet_limit (hz : z ∈ buffer n 0) :
    Tendsto (fun k => approxPoint V k z) atTop (𝓝 (packet V z)) := by
  obtain ⟨R,hR,hz'⟩ := ((eventually_ge_atTop (1:ℝ)).and (window_eventually hz)).exists
  have h : Continuous (lineTo z) := continuous_iff_continuousAt.mpr fun t =>
    (line_analytic z t).continuousAt
  obtain ⟨D,ho,hc',hs,h₀,h₁⟩ := line_domain ((window_open n R).preimage h)
    (fun _ ht => window_line hz' ht)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (step_small hR)
  let F (j : ℕ) (t : ℂ) := approxPoint V (j+k) (lineTo z t)
  have hf (j) : DifferentiableOn ℂ (F j) D := fun t ht =>
    ((approxPoint_analytic hi hc he hv _ _ _ (window_subset hR (hk _ (Nat.le_add_left k j))
      (hs ht))).comp (line_analytic z t)).differentiableAt.differentiableWithinAt
  have hb (j t) (ht : t ∈ D) : ‖F j t‖ ≤ pointConst ν n * R^degree n :=
    approx_bound hi hc he hv hd hR (hk _ (Nat.le_add_left k j)) (hs ht)
  have ht : ∀ᶠ u : ℝ in 𝓝[>] 0, CauchySeq (fun j => F j (0+u)) := by
    have h' : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [h'.eventually (ho.mem_nhds h₀)] with u hu
    have hm : lineTo z u ∈ window n R := hs hu
    have hm' := buffer_mono (show 0 ≤ 8/R by have := zero_lt_one.trans_le hR; positivity) hm.1
    rw [line_real] at hm'
    simp only [F,zero_add,line_real]
    exact ((tendsto_add_atTop_iff_nat k).mpr (point_limit hi hc he hv (wick_buffer.mp hm'))).cauchySeq
  obtain ⟨g,_,hg⟩ := vitali ho hc' h₀ hf hb ht
  have hh := hg Complex.I h₁
  simp only [F,line_end] at hh
  have hlim := (tendsto_add_atTop_iff_nat (f := fun j => approxPoint V j z) k).mp hh
  unfold packet
  rw [hlim.limUnder_eq]
  exact hlim

lemma packet_bound (hR : 1 ≤ R) (hz : z ∈ window n R) :
    ‖packet V z‖ ≤ pointConst ν n * R^degree n := by
  have hp := zero_lt_one.trans_le hR
  refine le_of_tendsto (packet_limit hi hc he hv hd
    (buffer_mono (by positivity : 0 ≤ 8/R) hz.1)).norm ?_
  exact (step_small hR).mono fun _ hk => approx_bound hi hc he hv hd hR hk hz

lemma packet_analytic (n : ℕ) : AnalyticOnNhd ℂ (packet V) (buffer n 0) := by
  intro z hz
  obtain ⟨R,hR,hz'⟩ := ((eventually_ge_atTop (1:ℝ)).and (window_eventually hz)).exists
  have hp := zero_lt_one.trans_le hR
  exact local_limit (C := pointConst ν n * R^degree n) (l := atTop) (f := approxPoint V)
    ((window_open n R).mem_nhds hz') ((step_small hR).mono fun k hk =>
      ⟨(approxPoint_analytic hi hc he hv n k).differentiableOn.mono (window_subset hR hk),
        fun _ hw => approx_bound hi hc he hv hd hR hk hw⟩)
    (fun _ hw => packet_limit hi hc he hv hd (buffer_mono (by positivity : 0 ≤ 8/R) hw.1))

end
end ConformalQFT.Spacetime.Wick
