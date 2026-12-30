import ConformalPhi4.Volume.FiniteSupport

/-! Removal of the volume cutoff for a single terminal insertion. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Polymer GasLog Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m b κ : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {w : Varying} {y : Blk} {v : Finset Blk → ℂ}

def endSingle (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (v : Finset Blk → ℂ) :=
  ∑' X, v X * (rInfinite A g m n X : ℂ)

def markRatio (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (w : Activities a) :=
  let K := fun X => torusK A g m n a X 0
  let V := siteWeight a A g m n 0
  Marked V K (fun X => w X 0) / Z V K

theorem markRatio_sum (hc : A.Critical g m) (n : ℕ) (w : Activities a) :
    markRatio a A g m n w = ∑ X, w X 0 * (terminal a A g m n X : ℂ) := by
  unfold markRatio
  rw [marked_ratio]
  simp only [terminal_eq hc]

lemma norm_terminal (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
    (ha : 29 ≤ a) (X : Finset (Site a)) : ‖(terminal a A g m n X : ℂ)‖ ≤ 2^X.card := by
  obtain ⟨hp,hu,_⟩ := terminal_bounds room hc n ha X
  rwa [Complex.norm_real,Real.norm_of_nonneg hp.le]

omit [NeZero a] [NeZero P.L] in
lemma local_of_anchor {k : Data A} (hy : y.lev = 0)
    (hk : SupportedOnPolymers P.L 0 k)
    (hr : ∀ᶠ q in atTop, At (residue (q+3) y) (w q))
    (hv : ∀ᶠ q in atTop, AnchoredEq A (w q) k y) :
    LocalLimit w y (fun X => k X 0) := by
  refine ⟨hy,hr,fun X hx => hk X (fun h => hx h.2) _,fun X hx => ?_⟩
  have hs : Level (insert y X) := by
    intro x h; rcases mem_insert.mp h with rfl|h
    · exact hy
    exact hx _ h
  obtain ⟨r,hr⟩ := (window_eventually hs).exists
  have hX : X ⊆ window r := (subset_insert _ _).trans hr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hv,eventually_ge_atTop (2*r)] with q hq hq'
  have ha : 2*r+2 ≤ q+3 := by omega
  have he : unchart (q+3) r (residue (q+3) y) = y.pos := by
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (hr (mem_insert_self _ _))
    subst y; exact unchart_eq ha hb
  have hf : RootedAt y (project (q+3) X) (unchart (q+3) r) :=
    ⟨(chart_lift ha).mono (chart_contains _ hX),fun _ => he⟩
  rw [hq _ _ hf _ (periodic_zero _),chart_section ha hX,evalData,map_zero]

theorem terminal_single_sum (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
    (hw : ∀ᶠ q in atTop, NormBound A κ (w q) b) (hv : LocalLimit w y v) :
    Summable (fun X => v X * (rInfinite A g m n X : ℂ)) ∧
      Tendsto (fun q => markRatio (q+3) A g m n (w q)) atTop (𝓝 (endSingle A g m n v)) := by
  let p := fun q : ℕ => project (q+3)
  let F := fun (q : ℕ) (Y : Finset (Site (q+3))) => w q Y 0 * (terminal (q+3) A g m n Y:ℂ)
  have h₁ (X) (hx : Level X) : Tendsto (fun q => F q (p q X)) atTop
      (𝓝 (v X * (rInfinite A g m n X:ℂ))) :=
    (hv.limit X hx).mul ((Complex.continuous_ofReal.tendsto _).comp (terminal_limit room hc n hx))
  have h₂ : ∀ᶠ q in atTop, ∑ Y, 2^Y.card * ‖F q Y‖ ≤ b := by
    filter_upwards [hw,hv.atRoot,eventually_ge_atTop 26] with q hq hr ha
    refine le_trans (sum_le_sum fun Y _ => ?_) (hq.total hr)
    unfold F
    rw [norm_mul,mul_comm ‖w q Y 0‖,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (norm_terminal room hc n (by omega) Y)
      (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
  have h := tight_sum Level p (fun _ Y => Y.card) F _ eventually_project_inj h₁
    (fun X hx => by rw [hv.valid X hx,zero_mul]) h₂
  have ht := h (fun d => by
    obtain ⟨S,hS,h⟩ := hv.small (hw.mono fun _ hq => hq.2.1) d
    refine ⟨S,hS,h.mono fun q hq Y hy hd => ?_⟩
    obtain ⟨X,hX,hp⟩ := hq Y (left_ne_zero_of_mul hy) hd
    subst Y
    exact @mem_image_of_mem _ _ (Classical.typeDecidableEq _) _ _ _ hX)
  exact ⟨ht.1,ht.2.congr (fun q => (markRatio_sum hc n (w q)).symm)⟩

end
end ConformalPhi4.Volume
