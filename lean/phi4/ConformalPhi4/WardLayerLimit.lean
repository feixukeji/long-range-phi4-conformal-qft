import ConformalPhi4.WardLayerConnected
import ConformalPhi4.WardLayerEnd

/-! 同层无限体积的末端取值与两洞指数衰减。 -/
open Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling Step Cluster Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {L i σ : ℕ} {hσ : 2 ≤ σ} {X Y : Finset Blk} {d : ℕ}

theorem Orbit.infinite_connected (O : Orbit P e) (he : P.A*e ≤ 1)
    (hv : P.coeff*e ≤ Real.log 2) (hsmall : P.zeroCoeff*e^2 ≤ 1/4)
    (hs : P.coeff*e + 6*(P.zeroCoeff*e^2) ≤ Real.log 2/2)
    (hx : ∀ x ∈ X, x.lev = i) (hy : ∀ y ∈ Y, y.lev = i)
    (hd : Disjoint X Y) (hgap : BlockGap X Y (d+1:ℝ)) :
    |O.infiniteRatio i (X ∪ Y) - O.infiniteRatio i X * O.infiniteRatio i Y| ≤
      2^(X.card+Y.card) * (2 / Real.log 2) * (6 * (P.zeroCoeff*e^2) / 2^d) := by
  let V := fun A : Finset Blk => A.filter fun x => x.lev = i
  have hV (A) (x) (hx : x ∈ V A) := (mem_filter.mp hx).2
  have hex (x : Blk) (hx : x.lev = i) : ∀ᶠ A in atTop, x ∈ V A :=
    (eventually_ge_atTop ({x} : Finset Blk)).mono fun _ ha =>
      mem_filter.mpr ⟨ha (mem_singleton_self x),hx⟩
  have hxy : ∀ z ∈ X ∪ Y, z.lev = i := fun z hz => (mem_union.mp hz).elim (hx z) (hy z)
  have hu := O.ratio_limit he hv hsmall hxy V hV hex
  have ht := O.ratio_limit he hv hsmall hx V hV hex
  have ht' := O.ratio_limit he hv hsmall hy V hV hex
  refine le_of_tendsto (hu.sub (ht.mul ht')).abs ?_
  have hev : ∀ᶠ A in atTop, X ∪ Y ⊆ V A :=
    (eventually_all_finset _).mpr fun z hz => hex _ (hxy z hz)
  filter_upwards [hev] with A ha
  exact O.layer_connected he hv hsmall hs (hV A) (subset_union_left.trans ha)
    (subset_union_right.trans ha) hd hgap

/-- 锚点使整个插入和被单一根块的星范数控制。 -/
theorem sum_controlled_by_star {x : Blk} (hx : x.lev = i) (hl : 2 ≤ (L:ℝ)^5)
    {k : Finset Blk → ℝ} (hk : ∀ X, k X ≠ 0 → IsPoly L i X ∧ x ∈ X)
    {K : RemainderData σ hσ} (hval : ∀ X, IsPoly L i X → (k X : ℂ) = K X 0)
    {B t : ℝ} (hb : 0 ≤ B) (hK : globalZeroNorm L i 0 t K ≤ ENNReal.ofReal B) :
    Summable (fun X => 2^X.card * |k X|) ∧ ∑' X, 2^X.card * |k X| ≤ B := by
  have hn : polymerNorm L i 0 (fun X => ENNReal.ofReal |k X|) ≤ ENNReal.ofReal B := by
    refine (polymerNorm_mono_poly (v := fun X => zeroFieldNorm t (K X)) ?_).trans hK
    intro X hX
    rw [← Real.norm_eq_abs,← Complex.norm_real,hval X hX]
    exact value_le_zero _ _
  have hzero (X) (hX : ¬ Conn (Tch L) X) : k X = 0 :=
    Classical.byContradiction fun h => hX (hk X h).1.1
  have h (s : Finset (Finset Blk)) : ∑ X ∈ s, 2^X.card * |k X| ≤ B := by
    let A := insert x ((s.biUnion id).filter (fun y => y.lev = i))
    have ha (y) (hy : y ∈ A) : y.lev = i := by
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact (mem_filter.mp hy).2
    have hs := finite_pinned hb hn ha hzero (mem_insert_self x _)
    rw [← sum_filter_of_ne (p := fun X => k X ≠ 0) (by intro X _ h0 h'; exact h0 (by simp [h']))]
    refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le_two hl X.card) (abs_nonneg _)) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun X _ _ => by positivity)) hs
    intro X hX
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(hk X h₂).2⟩
    exact fun y hy => mem_insert_of_mem (mem_filter.mpr ⟨mem_biUnion.mpr ⟨X,h₁,hy⟩,(hk X h₂).1.2 y hy⟩)
  exact ⟨summable_of_sum_le (fun _ => by positivity) h, Real.tsum_le_of_sum_le (fun _ => by positivity) h⟩

theorem Plan.end_star (P : Plan N) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e) (i : ℕ) (x : Blk), x.lev = i →
      ∀ (K : RemainderData σ hσ) (k : Finset Blk → ℝ),
      (∀ X, k X ≠ 0 → IsPoly P.L i X ∧ x ∈ X) →
      (∀ X, IsPoly P.L i X → (k X : ℂ) = K X 0) →
      ∀ B : ℝ, 0 ≤ B → globalZeroNorm P.L i 0 (referenceRadius P.L e) K ≤ ENNReal.ofReal B →
      (∀ Λ, (∀ y ∈ Λ, y.lev = i) → |O.endValue Λ k| ≤ B) ∧
      |∑' X, k X * O.infiniteRatio i X| ≤ B ∧
      ∀ V : ℕ → Finset Blk, (∀ n, ∀ y ∈ V n, y.lev = i) →
        (∀ y : Blk, y.lev = i → ∀ᶠ n in atTop, y ∈ V n) →
        Tendsto (fun n => O.endValue (V n) k) atTop (𝓝 (∑' X, k X * O.infiniteRatio i X)) := by
  filter_upwards [P.layer_end] with e h
  intro O i x hx K k hk hval B hb hK
  have hl : 2 ≤ (P.L:ℝ)^5 := (by norm_num : (2:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  obtain ⟨hs,ht⟩ := sum_controlled_by_star hx hl hk hval hb hK
  obtain ⟨_,hi,hf,hlim⟩ := h O i k (fun X hx => (hk X hx).1.2) hs
  exact ⟨fun Λ hΛ => (hf Λ hΛ).trans ht,hi.trans ht,hlim⟩

end ConformalPhi4.BMS
