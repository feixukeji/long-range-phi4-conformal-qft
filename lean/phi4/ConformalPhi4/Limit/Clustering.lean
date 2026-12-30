import ConformalPhi4.Limit.NearBox

/-! 任意固定双截断的指数聚类。衰减长度可依赖 n,m，不影响先取空间极限。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ H C R U c d K Z Δ : ℝ} {A : D.Dynamics P ε}
  {γ : ℕ → Measure Sm} {L M r j k n m : ℕ} {f : Test}

def ClusterAt (t Z : ℝ) (F : E3 → E3 → ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖x-y‖ ≤ Z → |F x y| ≤ B * spaceWeight (t • x)

def ConnectedPower (γ : ℕ → Measure Sm) (W W₀ : ℕ → Sm → ℝ) (j k : ℕ) (x y : E3) :=
  localLimit γ W (powers j k x y) - localLimit γ W₀ (powers j k x y)

lemma power_local_bound {W : ℕ → Sm → ℝ} (h : DegreeSix γ W) (hj : j+k ≤ 6) :
    ∃ B, ∀ x y, |localLimit γ W (powers j k x y)| ≤ B := by
  obtain ⟨B,hB⟩ := (h j k hj).2.1
  exact ⟨B,fun x y => le_of_tendsto ((h j k hj).tendsto x y).abs
    (Eventually.of_forall fun _ => hB ..)⟩

lemma cluster_extend {t R : ℝ} {F : E3 → E3 → ℝ}
    (hb : ∃ B, ∀ x y, |F x y| ≤ B)
    (hu : ∃ C, ∀ x y, R ≤ ‖x‖ → ‖x-y‖ ≤ Z → |F x y| ≤ C * spaceWeight (t • x)) :
    ClusterAt t Z F := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hu
  let a := (2:ℝ)^(-(‖t‖*R))
  have hp : 0 < a := by unfold a; positivity
  refine ⟨|C| + |B| / a,by positivity,fun x y hxy => ?_⟩
  have hn := (spaceWeight_pos (t • x)).le
  rcases le_total R ‖x‖ with h|h
  · exact (hC x y h hxy).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) hn)
  have hs : a ≤ spaceWeight (t • x) := by
    rw [spaceWeight,norm_smul]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg
      (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
  exact (hB x y).trans ((le_abs_self _).trans (le_trans
    (div_mul_cancel₀ |B| hp.ne').symm.le (mul_le_mul (le_add_of_nonneg_left (abs_nonneg _))
      hs hp.le (by positivity))))

theorem zero_clustering (h : SingleFormula D P ε) (h' : InsertionFormula D P ε)
    (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (src : SourceEstimate D P ε R H) (sh : ShiftEstimate D P ε C)
    (hm : MergeEstimate D P ε 0 R c) (hc : A.Critical g μ) (hg : 0 < g)
    (ht : Terminal A g μ K M) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc' : 0 ≤ c)
    (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (0+M) q (γ q))
    (hf : HasCompactSupport f) (hr : Encloses (blocks r) f) (hR : mass (f ∘ euclid) ≤ R)
    (hZ : 0 ≤ Z) (hj : j+k ≤ 6)
    (h₁ : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L 0 M f))
    (h₂ : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L 0 M 0)) :
    let W := weightAt D (scalingDimension ε) g μ P.L 0 M
    ClusterAt (spatialRate P.L M) Z (ConnectedPower γ (W f) (W 0) j k) := by
  intro W
  obtain ⟨t,ht'⟩ := exists_nat_ge (Z+1)
  let X := nearBox 0 t
  let U := (polymerWeight P.L 0 X * ENNReal.ofReal (monoCost A X (j+k))).toReal
  obtain ⟨B,hB⟩ := power_local_bound h₁ hj
  obtain ⟨B',hB'⟩ := power_local_bound h₂ hj
  refine cluster_extend (R := reachBound P.L M r t)
    ⟨B+B',fun x y => (abs_sub ..).trans (add_le_add (hB x y) (hB' x y))⟩
    ⟨responsePrice A H C R c K U r M f,fun x y hx hxy => ?_⟩
  obtain ⟨hd,hap,hgap⟩ := distant_box P.odd.pos hx
  have hu : polymerWeight P.L 0 (nearBox x t) * ENNReal.ofReal (monoCost A (nearBox x t) (j+k))
      ≤ ENNReal.ofReal U := by
    unfold U
    rw [ENNReal.ofReal_toReal (by unfold polymerWeight; finiteness)]
    simp only [X,monoCost,polymerWeight,nearBox_card,le_refl]
  let u : ↥(nearBox x t) := ⟨siteOf x,nearBox_site ht' (by simpa using hZ)⟩
  let v : ↥(nearBox x t) := ⟨siteOf y,nearBox_site ht' hxy⟩
  rw [← weight_rate P.odd.pos]
  exact far_powers h h' he hs src sh hm hc hg ht hH hC hc' law hf hr hR (nearBox_poly P.odd.pos x t)
    u v (siteOf_cube x) (siteOf_cube y) (by omega : j+k ≤ 9) ENNReal.toReal_nonneg hu hap hd hgap

lemma weight_origin (D : DCutoff) (Δ g μ : ℝ) (L n m : ℕ) (hl : 1 ≤ L)
    (hf : HasCompactSupport f) :
    ∃ k : Test, HasCompactSupport k ∧
      weightAt D Δ g μ L n m f = weightAt D Δ g μ L 0 (n+m) k := by
  have hp := pow_pos (by exact_mod_cast hl : (0:ℝ)<L) n
  let k := sch (bareTest ((L:ℝ)^n) Δ f) (bare_cs Δ hp hf)
  have hk : HasCompactSupport k := (bare_cs Δ hp hf).comp_homeomorph euclid.symm.toHomeomorph
  refine ⟨k,hk,?_⟩
  have he : bareSource ((L:ℝ)^0) Δ k = bareSource ((L:ℝ)^n) Δ f := by
    funext x
    simp only [bareSource,nextSource,pow_zero,inv_one,Real.one_rpow,one_smul,one_mul]
    rfl
  funext q
  rw [weightAt,weightAt,Nat.zero_add,he]

theorem Input.clustering (h : Input D P) (hm : MarkInput D P K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (scalingDimension ε) P.L (n+m) q (γ q)) →
    ∀ f : Test, HasCompactSupport f → ∀ Z : ℝ, 0 ≤ Z → ∀ j k : ℕ, j+k ≤ 6 →
      let W := weightAt D (scalingDimension ε) g μ P.L n m
      ClusterAt (spatialRate P.L (n+m)) Z (ConnectedPower γ (W f) (W 0) j k) := by
  obtain ⟨H,hH⟩ := hm.source
  obtain ⟨C,hC,hsh⟩ := hm.shift
  obtain ⟨c,hc⟩ := hm.merge 0 (by norm_num)
  obtain ⟨B,_,ht⟩ := h.terminal
  filter_upwards [h.single,h.insertion,h.degreeSix,hH,hsh,hc,ht,costs_small P 0 (d := 1) one_pos]
    with ε hs hi hd hH hsh hc ht he
  intro A g μ hcrit hg n m γ law f hf Z hZ j k hj W
  obtain ⟨l,hl,heq⟩ := weight_origin D (scalingDimension ε) g μ P.L n m P.odd.pos hf
  have he' : weightAt D (scalingDimension ε) g μ P.L n m 0 =
      weightAt D (scalingDimension ε) g μ P.L 0 (n+m) 0 := by
    funext q φ; rw [weightAt_zero,weightAt_zero,Nat.zero_add]
  unfold W
  rw [heq,he']
  have law' : ∀ q, D.Gaussian (scalingDimension ε) P.L (0+(n+m)) q (γ q) := by
    rw [Nat.zero_add]; exact law
  have h₁ := hd A g μ hcrit hg 0 (n+m) γ law'
  let R := mass (l ∘ euclid)
  have hR : 0 ≤ R := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨r,_,hr⟩ := common_region P.odd.pos hl.isCompact
  exact zero_clustering hs hi he.1 he.2.1 (hH R hR).2 hsh (hc R hR).2 hcrit hg
    (ht A g μ hcrit _) (hH R hR).1.le hC.le (hc R hR).1.le law' hl (hr l (Set.Subset.refl _))
    le_rfl hZ hj (h₁ l hl) (h₁ 0 HasCompactSupport.zero)

end
end ConformalPhi4.Limit
