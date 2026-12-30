import ConformalPhi4.Volume.TightSum

/-! Small anchored polymers on varying tori come from a fixed finite
window. This also supplies the finite-set injectivity needed for sums. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Polymer GasLog Classical

def Level (X : Finset Blk) := ∀ x ∈ X, x.lev = 0

variable {a r s L : ℕ} {X Y : Finset Blk} {y : Blk}

lemma project_union (a : ℕ) (X Y : Finset Blk) :
    project a (X ∪ Y) = project a X ∪ project a Y := image_union _ _

lemma chart_contains (a : ℕ) (hx : X ⊆ window r) : project a X ⊆ chart a r := by
  rw [← project_chart]; exact projection_subset _ hx

theorem eventually_project_inj (S : Finset (Finset Blk)) (hs : ∀ X ∈ S, Level X) :
    ∀ᶠ q : ℕ in atTop, Set.InjOn (project (q+3)) S := by
  obtain ⟨r,hr⟩ := ((eventually_all_finset S).mpr
    (fun X hx => window_eventually (hs X hx))).exists
  filter_upwards [eventually_ge_atTop (2*r)] with q hq
  intro X hx Y hy he
  have hu := congrArg (image (block 0 ∘ unchart (q+3) r)) he
  rwa [chart_section (by omega) (hr _ hx),chart_section (by omega) (hr _ hy)] at hu

theorem project_apart (hL : 0 < L) (hx : Level X) (hy : Level Y) :
    ∀ᶠ q : ℕ in atTop, Apart Adj (project (q+3) X) (project (q+3) Y) ↔ Apart (Tch L) X Y := by
  obtain ⟨r,h₁,h₂⟩ := ((window_eventually hx).and (window_eventually hy)).exists
  filter_upwards [eventually_ge_atTop (2*r)] with q hq
  have ha : 2*r+2 ≤ q+3 := by omega
  have ht (x) (hm : x ∈ X) (y) (hn : y ∈ Y) :
      Adj (residue (q+3) x) (residue (q+3) y) ↔ Tch L x y := by
    rw [same_touch hL (hx x hm) (hy y hn),
      (chart_lift ha).adj_iff (chart_contains _ h₁ (residue_mem_project _ hm))
        (chart_contains _ h₂ (residue_mem_project _ hn))]
    unfold residue
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (h₁ hm)
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (h₂ hn)
    simp only [block,unchart_eq ha hb,unchart_eq ha hc]
  simp only [Apart,project,forall_mem_image]
  exact forall_congr' fun x => forall_congr' fun hx' =>
    forall_congr' fun y => forall_congr' fun hy' => not_congr (ht _ hx' _ hy')

local instance (priority := high) fsEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem short_window [NeZero a] {Z : Finset (Site a)}
    (hy : y ∈ window r) (hs : r+2*Z.card+2 ≤ s) (ha : 2*s+2 ≤ a)
    (hc : Conn Adj Z) (hz : residue a y ∈ Z) :
    ∃ X ∈ (window s).powerset, project a X = Z := by
  have ht : Z ⊆ chart a s := by
    intro i hi
    by_contra hn
    have hb := chart_buffer (a := a) (singleton_subset_iff.mpr hy) (s := s)
      (d := 2*Z.card+1) (by omega) ha Z
    have he : Z ∈ bridges Adj univ (nbr Adj univ (project a {y})) (univ \ chart a s) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hc⟩,
        not_disjoint_iff.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,_,residue_mem_project a
          (mem_singleton_self y),adj_refl _⟩,hz⟩,
        not_disjoint_iff.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hn⟩,hi⟩⟩
    have := hb he
    omega
  refine ⟨Z.image (block 0 ∘ unchart a s),mem_powerset.mpr ?_,
    ((chart_lift ha).mono ht).project_blocks _⟩
  have hh := image_subset_image (f := block 0 ∘ unchart a s) ht
  have he := chart_section ha (Subset.refl (window s))
  rw [project_chart] at he
  exact hh.trans he.subset

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε κ b : ℝ} {A : D.Dynamics P ε}

abbrev Varying := ∀ q : ℕ, Activities (q+3)

structure LocalLimit (w : Varying) (y : Blk) (v : Finset Blk → ℂ) : Prop where
  lev : y.lev = 0
  atRoot : ∀ᶠ q in atTop, At (residue (q+3) y) (w q)
  valid : ∀ X, ¬ Level X → v X = 0
  limit : ∀ X, Level X → Tendsto (fun q => w q (project (q+3) X) 0) atTop (𝓝 (v X))

lemma LocalLimit.small {w : Varying} {v : Finset Blk → ℂ}
    (hv : LocalLimit w y v) (hw : ∀ᶠ q in atTop, Supported (w q)) (n : ℕ) :
    ∃ S : Finset (Finset Blk), (∀ X ∈ S, Level X) ∧
      ∀ᶠ q in atTop, ∀ Y, w q Y 0 ≠ 0 → Y.card < n → ∃ X ∈ S, project (q+3) X = Y := by
  obtain ⟨r,hr⟩ := (window_eventually (X := {y}) (by simpa using hv.lev)).exists
  let s := r+2*n+2
  refine ⟨(window s).powerset,fun X hx x hm => window_lev _ x (mem_powerset.mp hx hm),?_⟩
  filter_upwards [hv.atRoot,hw,eventually_ge_atTop (2*s)] with q hq hs hq' Y hy hn
  have hc : Conn Adj Y := by_contra fun h => hy (congrFun (hs Y h) 0)
  have hm : residue (q+3) y ∈ Y := by_contra fun h => hy (congrFun (hq Y h) 0)
  exact short_window (singleton_subset_iff.mp hr) (by unfold s; omega) (by omega) hc hm

theorem NormBound.total {a : ℕ} [NeZero a] {u : Activities a} (hu : NormBound A κ u b)
    {i : Site a} (hi : At i u) :
    (∑ X, (4:ℝ)^X.card * ‖u X 0‖) ≤ b := by
  obtain ⟨_,_,k,_,hk,hj⟩ := hu
  have hl : (4:ℝ) ≤ (P.L:ℝ)^5 := (by norm_num : (4:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  have hn (X) : ‖u X 0‖ ≤ k X := by
    have he := ((hj X) 0 (periodic_zero _) 0 (Direction.zero (h_pos A).le X)).2
    rw [reg_zero,mul_one] at he
    refine le_trans ?_ he
    simpa only [along,zero_smul,add_zero] using JetN.norm_le_Jn 9 (along (u X) 0 0) 0
  rw [← sum_filter_of_ne (p := fun X => i ∈ X) (fun X _ h =>
    by_contra fun hn => h (by simp [hi X hn]))]
  have hb := hk.bound i
  rw [rootSum,powerset_univ] at hb
  exact (sum_le_sum fun X _ => mul_le_mul (pow_le_pow_left₀ (by norm_num) hl _) (hn X)
    (norm_nonneg _) (by positivity)).trans hb

end
end ConformalPhi4.Volume
