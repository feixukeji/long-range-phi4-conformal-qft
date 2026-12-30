import ConformalQFT.BridgeBill
import ConformalQFT.BridgeGain
import ConformalQFT.BridgeResponse
import ConformalQFT.BridgeRead

/-! Propagation of an observable along a finite path of periodic shells.
The same numerical sequence controls both choices for the last shell. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local At Carries reg regionAt down)
open FluctuationLaw (smearSource smearSource_measurable)
open Mesh.Quotient (PairData expCost expCost_pos source)
open Mesh.Quotient.Marks (price price_pos bill_mono massAt mass_le major major_pos
  region_poly region_card price_le summable_major)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Dg Volume.fibreLoss RG.Shell.step

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε T b M R : ℝ} {a : ℕ} [NeZero a] {B : Finset Blk} {u : E3 → ℝ}

theorem uniform_estimates (N : NoiseBasis ρ) {κ : ℝ} (hk : 0 < κ) :
    ∃ c₀ > (0:ℝ), ∀ c ∈ Set.Ioc 0 c₀, ∀ᶠ L : ℕ in atTop,
    ∀ P : Plan N, P.L = L → P.κ = κ → P.c = c → Wide P → Volume.Boosted P 27 →
    Volume.Boosted P 81 → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D : DCutoff} (A : D.Dynamics P ε)
    [NeZero P.L], Volume.TerminalRoom A → ∃ T, Estimates A T := by
  obtain ⟨c₀,hc₀,h⟩ := gain_uniform N κ hk
  refine ⟨c₀,hc₀,fun c hc => ?_⟩
  filter_upwards [h c hc] with L hL P hPL hκ hPc hw h₁ h₂
  filter_upwards [hL P hPL hκ hPc,cheap_small P,available h₁ h₂,response_uniform P]
    with ε hg hs hv hr D A _ room
  obtain ⟨T,hT,hr⟩ := hr
  refine ⟨T,hs,hT,room,hv,fun J y hy a _ ha K hk he => ?_⟩
  have hl := law_good A J hv (by omega : 3 ≤ a)
  exact ⟨hg A hw room.toRoom J y hy ha hl,hr A hw room.toRoom J y hy ha hl K hk he⟩

def bound (P : Plan N) (B : Finset Blk) (T M R : ℝ) :=
  major P.L B T (expCost N.K₁ M) M (R*price P.L B.card)

lemma positive (ht : 0 < T) (hm : 0 < M) (hr : 0 < R) (i : ℕ) :
    0 ≤ (bound P B T M R i).1 ∧ 0 < (bound P B T M R i).2 :=
  major_pos P.odd.pos ht (expCost_pos ..).le hm.le (mul_pos hr (price_pos P.odd.pos _)) i

variable (A : D.Dynamics P ε) [NeZero P.L]

def Tracked (B : Finset Blk) (T M R : ℝ) (i : ℕ) (p : PairData a) :=
  let r := bound P B T M R i
  Local p.2 ∧ Agree.Placed p.2 (regionAt P.L B i) ∧ ‖p.1‖ ≤ r.1 ∧ Mass A (2*P.κ) p.2 r.2

lemma progress (h : Estimates A T) (J J' : A.S.rg.Shell) (he : J.D.Cp = J'.D.C)
    (y : A.S.rg.Point) (hy : A.S.rg.size y ≤ 1/4) (hy' : A.S.rg.size (J.flow.f y) ≤ 1/4)
    {K : Family} (hk : valid A y J.D.C K) (ha : 29 ≤ a)
    (hd : IsPoly P.L 0 B) (hj : Volume.Located B u) (hM : 0 < M) (hm : Volume.mass u ≤ M)
    (hr : 0 < R) (i : ℕ) {p : PairData (a*P.L)} (hp : Tracked A B T M R i p) :
    let j := source P.L ε (smearSource u) i
    let γ := law A J a
    let q := transfer A J y γ (K (a*P.L)) (regionAt P.L B i) j p
    let W := advance A J y K
    Tracked A B T M R (i+1) q ∧ ‖q.1-p.1‖ ≤ (bound P B T M R i).2 ∧
      ∀ φ ∈ DCutoff.periodicSet a,
      (∫ ζ, value A y (J.D.cov.C 0) (K (a*P.L)) j p (down P.L ε φ+ζ) ∂γ) =
        vac A J y a * value A (J.flow.f y) (J.D.cov.Cp 0) (W a) (j ∘ down P.L ε) q φ := by
  rw [source_iterate]
  intro j γ q W
  obtain ⟨hl,hs,hc,hb⟩ := hp
  obtain ⟨hcheap,ht,room,hv,hstep⟩ := h
  have hγ := law_good A J hv (by omega : 3 ≤ a)
  have ha' := ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos)
  obtain ⟨hu,hu'⟩ := hk _ ha'
  obtain ⟨hg,hresponse⟩ := hstep J y hy a ha _ hu hu'
  have hW := advance_valid A J y hv room.toRoom (hy.trans (by norm_num)) hk
  rw [he] at hW
  obtain ⟨hw,hw'⟩ := hW a ha
  have hseed := (units A J y hcheap room.toRoom ha' hy hu hu').1 (regionAt P.L B i)
  have hn := (units A J' (J.flow.f y) hcheap room.toRoom ha hy' hw hw').2
  have hcp : J'.D.cov.C 0 = J.D.cov.Cp 0 := congrArg (fun v : Sm => (v:E3 → ℝ) 0) he.symm
  rw [hcp] at hn
  have hi := region_poly P.odd hd i
  have hj' := hj.iterate P.odd (dim ε) i
  have hmi : 0 < massAt M i := by unfold massAt; positivity
  have hpos := (positive (P := P) (B := B) ht hM hr i).2
  obtain ⟨hi₁,hi₂⟩ := pay A J y hγ ha hy hu hg hresponse ht hi hj' hmi
    (mass_iterate A hm i) (mass_le hM.le i) hseed hn hl hs hpos hb
  have hq : ‖q.1-p.1‖ ≤ (bound P B T M R i).2 := hi₁
  have hjm := smearSource_measurable hj'.1
  have hsup := Agree.seed_placed A y (J.D.cov.C 0) hu.2.1 hi 0
  refine ⟨⟨transfer_local A J y hγ.1 hu.1 hl hjm,?_,?_,?_⟩,hq,fun φ hφ =>
    value_step A J y hγ ha (hy.trans (by norm_num)) hu hφ hi.1.1 hj' hs.1 (hb.control hl)
      (hseed.double.control (seed_local A _ hu.1 _ _))⟩
  · rw [Volume.regionAt_succ]
    exact Agree.combine (Agree.forward_placed A J _ _ hu.2.1 hs _)
      (Agree.seed_placed A _ _ hw.2.1 (isPoly_blockAtLayer P.odd.pos (Volume.cover_poly P.odd hi)) _)
      (Agree.forward_placed A J _ _ hu.2.1 hsup _) _ _
  · exact (norm_le_norm_sub_add q.1 p.1).trans ((add_le_add hq hc).trans_eq (add_comm _ _))
  exact hi₂.increase (bill_mono ht.le (expCost_pos ..).le (price_pos P.odd.pos _).le
    hmi.le hpos.le (norm_nonneg _) (price_le P.odd.pos (region_card _ _ _)) le_rfl hc)

variable {J : ℕ → A.S.rg.Shell} {x : ℕ → A.S.rg.Point} {K : ℕ → Family}
    {i : ℕ} {H : Sm}

theorem march_bound (h : Estimates A T) (hd : IsPoly P.L 0 B) (hj : Volume.Located B u)
    (hM : 0 < M) (hm : Volume.mass u ≤ M) (hr : 0 < R)
    (hH : Volume.Confined B H) (hreg : largeReg (2*P.κ) (restrictSmooth 6 (by decide) B H) ≤ R)
    (hw : Path A J x K i) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
      Tracked A B T M R i (march A J x K B (smearSource u) (wrapped hH) i a) := by
  induction i with
  | zero =>
    filter_upwards [eventually_ge_atTop 29,
      Volume.wrap_cost (by linarith [P.κp] : 0 ≤ 2*P.κ) hH hd.2] with a ha hb _
    obtain ⟨hy,hk⟩ := hw.1 0 le_rfl
    obtain ⟨hu,he⟩ := hk a ha
    have hs := (units A (J 0) (x 0) h.1 h.2.2.1.toRoom ha hy hu he).1 B
    have hp : wrapped hH a ∈ DCutoff.periodicSet a := by
      rw [Agree.wrap_eq]; exact Volume.wrap_periodic _
    have hh := hs.shift hp (c := R) (fun X => by rw [Agree.wrap_eq]; exact (hb X).trans hreg)
    rw [march]
    refine ⟨seed_local A _ hu.1 B _,Agree.seed_placed A _ _ hu.2.1 hd _,norm_zero.le,?_⟩
    refine hh.congr ?_
    intro X φ _
    simp only [seed,add_zero]
  | succ i ih =>
    have ht : Tendsto (fun a => a*P.L) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n P.odd.pos) tendsto_id
    filter_upwards [eventually_ge_atTop 29,ht.eventually (ih (Agree.prev A hw))]
      with a ha hb _
    obtain ⟨hy,hk⟩ := hw.1 i (by omega)
    obtain ⟨hx,he,_⟩ := hw.2 i (by omega)
    have hy' : A.S.rg.size ((J i).flow.f (x i)) ≤ 1/4 := by
      rw [hx]; exact (hw.1 _ le_rfl).1
    rw [march]
    exact (progress A h (J i) (J (i+1)) he _ hy hy' hk ha hd hj hM hm hr i hb).1

end
end ConformalQFT.Lattice.Bridge
