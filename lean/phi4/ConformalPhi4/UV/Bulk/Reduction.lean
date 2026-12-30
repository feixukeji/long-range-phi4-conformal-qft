import ConformalPhi4.UV.Bulk.Vacuum

/-! 将单聚合物比较归结为两处同场的 Q 和单块上的部分抽取指数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {t : ℝ → ℝ}

def outgoing (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (X : Finset Blk)
    (φ : BMS.Field O.S.rg.σ O.S.rg.hσ X) :=
  let u := J.out (O.u k)
  localQ P.L 1 u.g J.D.cov.Cp u.w φ * cellFactor u.g u.m (J.D.cov.Cp 0) φ

def OutComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∀ d > (0:ℝ), ∀ᶠ k in atTop, ∀ X, IsPoly P.L 1 X → X.card ≤ 2 →
    fieldNorm O.S.rg.h P.κ (outgoing O (O.J k) k X - outgoing O J k X) ≤ ENNReal.ofReal d

lemma split (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (X : Finset Blk) :
    rem O J k X = output O J k X - outgoing O J k X := rfl

lemma output_regular (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (X : Finset Blk)
    (hi : bounded O I) (he : P.A * ε ≤ 1) : Regular (output O I k X) := by
  obtain ⟨_,A,_,hA,_⟩ := before_exists O I k hi he
  rw [hA.2]
  exact (estimate O I).background_regular P.κp.le
    (mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) P.odd _ A X

lemma sub_regular (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ)
    (hx : IsPoly P.L 1 X) (hi : bounded O I) (he : P.A * ε ≤ 1) :
    Regular (outgoing O I k X) := by
  have h : Regular (rem O I k X) := (I.rem_out (O.adm k)).regular X hx
  have heq : outgoing O I k X = output O I k X - rem O I k X := by
    rw [split,sub_sub_cancel]
  rw [heq]
  exact (output_regular O I k X hi he).sub h

theorem rem_small (he : P.A * ε ≤ 1) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hs : SmallEach P.L (fun k X => fieldNorm O.S.rg.h P.κ
      (output O (O.J k) k X - output O J k X))) (ho : OutComparison O J) :
    SmallEach P.L (fun k X => fieldNorm O.S.rg.h P.κ
      (rem O (O.J k) k X - rem O J k X)) := by
  intro n d hd
  filter_upwards [hs n _ (half_pos hd),ho _ (half_pos hd),eventually_gt_atTop 0] with k hk hq hk' X hx hn
  by_cases hc : X.card ≤ 2
  swap
  · rw [rem_eq _ _ _ (lt_of_not_ge hc),rem_eq _ _ _ (lt_of_not_ge hc)]
    exact (hk X hx hn).trans (ENNReal.ofReal_le_ofReal (half_le_self hd.le))
  have hh := hj.covariance hg hk'.ne'
  have h₁ : bounded O (O.J k) := ⟨_,hh.C_le true⟩
  have h₂ : bounded O J := ⟨_,hh.C_le false⟩
  have ha := (output_regular O _ k X h₁ he).sub (output_regular O _ k X h₂ he)
  have hb := (sub_regular O _ k hx h₁ he).sub (sub_regular O _ k hx h₂ he)
  have h₃ := (diff_bound ha hb O.S.rg.h P.κ O.S.rg.t).1
  have h₄ := add_le_add (hk X hx hn) (hq X hx hc)
  rw [split,split,sub_sub_sub_comm]
  exact h₃.trans (h₄.trans_eq (by rw [← ENNReal.ofReal_add (half_pos hd).le
    (half_pos hd).le,add_halves]))

structure LocalComparisons (O : Orbit P ε) (J : O.S.rg.Shell) : Prop where
  input : QComparison O J
  extraction : SingleComparison O J
  outgoing : OutComparison O J

theorem local_to_rem {C : ℝ} (hw : Wide O C) (he : P.A * ε < 1) (ht : O.Ten)
    (hb : Higher O) (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hc : LocalComparisons O J) :
    SmallEach P.L (fun k X => fieldNorm O.S.rg.h P.κ
      (rem O (O.J k) k X - rem O J k X)) :=
  rem_small he.le hj hg (output_small (blocked hw he ht hb hj hg hc.input) hc.extraction
    (vacuum h hj hg)) hc.outgoing

def LocalTest (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, O.S.D.g = t ε • D.bump → O.Ten →
    ∀ (ht : 0 < t ε) (A : (bump D (t ε) ht).Dynamics P ε)
      (he : A.S.rg = O.S.rg), LocalComparisons O (Transport.shell he A.J)

theorem polymer_of_local (hp : ComparisonPlan P) (h : LocalTest D t P) :
    PolymerComparison D t P := by
  have hm : ∀ᶠ ε in 𝓝[>] (0:ℝ), P.A * ε < 1 :=
    (show Tendsto (fun ε => P.A * ε) (𝓝[>] (0:ℝ)) (𝓝 0) from
      by simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul P.A).eventually_lt_const one_pos
  filter_upwards [h,wide hp,higher hp,second hp,hm] with ε hc hw hb hs he O hg ht ha A hA
  obtain ⟨C,_,hw'⟩ := hw O
  exact local_to_rem hw' he ht (hb O) (hs O) (reference_reindex ha hg A hA) hg
    (hc O hg ht ha A hA)

end
end ConformalPhi4.Flow.FC.UV.Bulk
