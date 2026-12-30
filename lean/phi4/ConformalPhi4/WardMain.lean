import ConformalPhi4.WardRemainder

/-! §9.3 和 §9.7(a)。小集用余下区域的势与半个调节子。
输出的每块权可以再乘 U，代价由大集的几何估计吸收。 -/

open Finset
namespace ConformalPhi4.Flow.Bulk

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound
open Classical

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {B : Bulk F}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ M₁ n A u : ℝ} {i : ℕ}
  {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ}

attribute [local irreducible] Dg

lemma tX_small (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀)
    {X : Finset Blk} (hX : X ⊆ mg L Om i) (h8 : X.card ≤ 8) (hc : Conn (Tch L) X)
    (hw : F.Bd X (w X) A) (hA : 0 ≤ A) :
    F.Bd (X.image (up (L := L))) (B.tX Om V0 i w X (X.image (up (L := L)))) (2 ^ 16 * K₀ * A) := by
  set Z := X.image (up (L := L)) with hZ
  have hZa := up_act h i hX
  have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl => (mem_act.1 (hZa hl)).1
  obtain ⟨hu, hkm⟩ := units_eq h i hZa
  have hXk : X ⊆ kids L Z := fun x hx => (mem_kids h.odd hZl).2 (mem_image_of_mem _ hx)
  have hZ8 : Z.card ≤ 8 := card_image_le.trans h8
  have hZp : IsPoly L (i + 1) Z :=
    ⟨conn_image (q := up (L := L)) (fun x y hxy => tch_mono (sub_up h.odd x) (sub_up h.odd y) hxy) hc, hZl⟩
  let a := kS (B.N i) (B.cells Om i) (w X)
  let b := fun φ => Real.exp (-∑ x ∈ kids L Z \ X, B.Vt x φ)
  let t := (∏ l ∈ Z, Real.exp (B.E0 l))⁻¹
  have h1 : ∏ l ∈ Z, B.cst ((mg L Om i).image (cls L Om i)) l = ∏ l ∈ Z, Real.exp (B.E0 l) :=
    prod_congr rfl fun l hl => by rw [cst, if_pos (by rw [image_mg h i]; exact hZa hl)]
  have ht : B.tX Om V0 i w X Z = fun φ => t * (a φ * b φ) := by
    funext φ
    have h2 : wt (vS (mg L Om i) B.Vt (B.Vv V0) φ) (kids L Z \ X) = b φ := by
      unfold b
      rw [wt, ← sum_neg_distrib, Real.exp_sum]
      exact prod_congr rfl fun x hx => by rw [vS, if_pos (hkm (Finset.mem_sdiff.1 hx).1)]
    rw [tX, hu, h1, h2]; rfl
  rw [ht]
  obtain ⟨na,ba⟩ := kS_half hT hX hw hA
  obtain ⟨c0,c1⟩ := prod_E0_inv hE hZ8
  have hup : ∀ {g : 𝔽 → ℝ} {Y : Finset Blk}, Y ⊆ kids L Z → F.Nice Y g → F.Nice Z g := by
    intro g Y hY hg
    refine ⟨fun φ ψ hφ => hg.loc φ ψ fun x hx => ?_, hg.meas, hg.sm⟩
    exact le_antisymm ((F.p_up x _).trans (hφ _ ((mem_kids h.odd hZl).1 (hY hx))).le)
      (apply_nonneg _ _)
  have nb : F.Nice Z b :=
    hup sdiff_subset (Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg.exp
  refine ⟨(nice_const _ _).mul ((hup hXk na).mul nb), fun φ f hf => ?_⟩
  obtain ⟨l,hl⟩ := hZp.1.1
  let E := Real.exp (∑ l ∈ Z, F.Q l φ / 2)
  have ee : E * E = ∏ l ∈ Z, F.G l φ := by
    unfold E
    rw [← Real.exp_add, ← sum_add_distrib, Real.exp_sum]
    exact prod_congr rfl fun l _ => by rw [G]; congr 1; ring
  have ha := ba φ f fun x hx => (F.p_up x f).trans (hf _ (mem_image_of_mem _ hx))
  have hb : J (fun s : ℝ => ((b (φ + s • f) : ℝ) : ℂ)) 0 ≤ K₀ * E :=
    (le_mul_of_one_le_right (J_nonneg _ _) (le_add_of_nonneg_right (apply_nonneg _ _))).trans
      (hT.B23 i Z hZp hZ8 X hXk h8 l hl φ f hf)
  have hc' := J_smul_le (t : ℂ) ((na.d2 φ f 0).mul (nb.d2 φ f 0))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0] at hc'
  have hmul := (J_mul_le (na.d2 φ f 0) (nb.d2 φ f 0)).trans
    (mul_le_mul ha hb (J_nonneg _ _) (by positivity))
  simp only [Complex.ofReal_mul]
  refine hc'.trans ((mul_le_mul c1 hmul (J_nonneg _ _) (by norm_num)).trans ?_)
  rw [← ee]
  change 2^8 * (A * (2^X.card * E) * (K₀ * E)) ≤ _
  have hk := zero_le_one.trans hT.K₀_ge
  have he : 0 < E := Real.exp_pos _
  calc _ ≤ 2^8 * (A * (2^8 * E) * (K₀ * E)) := by gcongr; norm_num
       _ = _ := by ring

/-- 将输出块权 M₁ 增大为 u M₁。无冻结块输入时增加的权至多为 u^(2|X|)。 -/
lemma change_weight (hm : 1 ≤ M₁) (hu : 1 ≤ u) {X : Finset Blk}
    (hx : u = 1 ∨ X ⊆ act Om i) :
    gw (γl Om (u*M₁) (i+1)) (X.image (cls L Om i)) ≤
      gw (γl Om M₁ (i+1)) (X.image (cls L Om i)) * (u^2) ^ (X \ fz L Om i).card := by
  rcases hx with rfl | hx
  · simp
  have he : X \ fz L Om i = X := sdiff_eq_self_of_disjoint
    (disjoint_left.2 fun x h₁ h₂ => fz_act h₂ (hx h₁))
  rw [he]
  set Z := X.image (cls L Om i)
  have hm' := one_le_mul_of_one_le_of_one_le hu hm
  calc _ ≤ ∏ l ∈ Z, γl Om M₁ (i+1) l * u ^ 2 := by
          apply prod_le_prod (fun l _ => zero_le_one.trans (one_le_γl hm' _ _))
          intro l _
          unfold γl
          split
          · exact le_of_eq (by ring)
          · rw [mul_comm u]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ hu (by decide)) (zero_le_one.trans hm)
       _ = gw (γl Om M₁ (i+1)) Z * (u^2)^Z.card := by rw [prod_mul_distrib, prod_const]; rfl
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hu) card_image_le)
          (gw_nonneg (one_le_γl hm _) _)

lemma change_weight_exp (hm : 1 ≤ M₁) (hu : 1 ≤ u) {X : Finset Blk}
    (hx : u = 1 ∨ X ⊆ act Om i) (C : ℝ) (hc : 0 ≤ C) :
    gw (γe (fz L Om i) (γl Om (u*M₁) (i+1)) 4) (X.image (cls L Om i)) * C ^ (X \ fz L Om i).card ≤
    gw (γe (fz L Om i) (γl Om M₁ (i+1)) 4) (X.image (cls L Om i)) *
      (u^2*C) ^ (X \ fz L Om i).card := by
  rw [gw_γe, gw_γe, mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (change_weight (L := L) hm hu hx) (Real.exp_pos _).le) (pow_nonneg hc _)).trans_eq ?_
  ring

/-- 分组求和。小集的项可替换为任一已去掉局部多项式的余项。 -/
theorem main_sum (h : Levels L Om) (hE : B.Est κ₀ cP R) (hcP : 0 ≤ cP)
    (hu : 1 ≤ u) (hm : (Real.exp 4 * (u^2 * 2 ^ Dg L)) ^ 217 ≤ M₁)
    (hw : InsF F Om x₀ M₁ i w ω n) (hy : yv L Om x₀ i ∈ mg L Om i)
    (ha : ∀ X, ω X ≠ 0 → u = 1 ∨ X ⊆ act Om i)
    (r : Finset Blk → Finset Blk → 𝔽 → ℝ) (hA : 0 ≤ A)
    (hr : ∀ X ∈ Sg L Om x₀ i, F.Bd (X.image (up (L := L))) (r X (X.image (up (L := L)))) (A * ω X)) :
    localBound F Om x₀ (u*M₁) (i+1) (fun Z φ =>
      (∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), r X Z φ) +
      ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z), B.tX Om V0 i w X Z φ)
      ((u^16 * A + θw (u^2 * 2^Dg L) M₁) * n) := by
  let C : ℝ := u^2 * 2^Dg L
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ one_le_two)
  have hm1 : 1 ≤ M₁ := (one_le_pow₀ (one_le_B hc)).trans hm
  have hm2 := one_le_mul_of_one_le_of_one_le hu hm1
  let G := γl Om (u*M₁) (i+1)
  let H := γl Om M₁ i
  let y := yv L Om x₀ i
  let S := (tl L Om (i+1)).powerset.filter fun Z => yv L Om x₀ (i+1) ∈ Z
  let b := fun (X Z : Finset Blk) => (2:ℝ)^(Z ∩ act Om (i+1)).card *
    ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X)
  have hn := hw.num.nonneg
  have hnn (X) := mul_nonneg (gw_nonneg (one_le_γl (Om := Om) hm1 i) X) (hn X)
  refine ⟨fun Z =>
    (∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), A * ω X) +
    ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z), b X Z, ?_, ?_, ?_⟩
  · intro Z
    exact add_nonneg (sum_nonneg fun X _ => mul_nonneg hA (hn X))
      (sum_nonneg fun X _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (hn X)))
  · intro Z _ _
    refine (normSys F).add ((normSys F).sum _ fun X hx => ?_) ((normSys F).sum _ fun X hx => ?_)
    · obtain ⟨h₁,rfl⟩ := mem_filter.1 hx
      exact hr X h₁
    · obtain ⟨h₁,rfl⟩ := mem_filter.1 hx
      obtain ⟨h₂,h₃,_⟩ := mem_filter.1 h₁
      exact tX_bad h hE hcP h₂ (hw.bd X h₂ h₃) (hn X)
  · have aux (P : Finset (Finset Blk)) (f : Finset Blk → Finset Blk) (g : Finset Blk → Finset Blk → ℝ)
        (d : ℝ) (hd : 0 ≤ d) (hp : ∀ X ∈ P, X ∈ polys (tl L Om i) ∧ y ∈ X)
        (hx : ∀ X ∈ P, gw G (f X) * g X (f X) ≤ d * (gw H X * ω X)) :
        ∑ Z ∈ S, gw G Z * ∑ X ∈ P.filter (fun X => f X = Z), g X Z ≤ d * n := by
      refine le_trans (b := ∑ Z ∈ S, ∑ X ∈ P.filter (fun X => f X = Z), d * (gw H X * ω X)) ?_ ?_
      · refine sum_le_sum fun Z _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun X hX => ?_
        obtain ⟨h₁,rfl⟩ := mem_filter.1 hX
        exact hx X h₁
      · refine (sum_fib_le S P f _ fun X _ => mul_nonneg hd (hnn X)).trans ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
          fun X _ _ => hnn X).trans hw.num.sum) hd
        exact mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 (hp X hX).1).1, (hp X hX).2⟩
    simp only [mul_add, sum_add_distrib]
    rw [add_mul]
    have hu0 := zero_le_one.trans hu
    refine add_le_add (aux (Sg L Om x₀ i) (Finset.image (up (L := L))) (fun X _ => A * ω X)
      _ (by positivity) (fun X hX => ?_) ?_)
      (aux (Sb L Om x₀ i) (Finset.image (cls L Om i)) b _ (θw_nonneg hc hm1) (fun X hX => ?_) ?_)
    · exact ⟨(mem_filter.1 hX).1,(mem_filter.1 hX).2.1⟩
    · intro X hX
      obtain ⟨_,_,hx,h8,_⟩ := mem_filter.1 hX
      have hz := up_act h i hx
      have hgw : gw G (X.image (up (L := L))) ≤ u^16 * gw H X := by
        rw [gw_const (c := (u*M₁)^2) fun x hx' => by show γl _ _ _ _ = _; rw [γl, if_pos (hz hx')],
          gw_const (c := M₁^2) fun x hx' => by show γl _ _ _ _ = _; rw [γl, if_pos (mg_act (hx hx'))],
          mul_pow, mul_pow]
        refine mul_le_mul ?_ (pow_le_pow_right₀ (one_le_pow₀ hm1) card_image_le) (by positivity)
          (by positivity)
        rw [← pow_mul]
        exact pow_le_pow_right₀ hu (by have := card_image_le (f := up (L := L)) (s := X); omega)
      refine (mul_le_mul_of_nonneg_right hgw (mul_nonneg hA (hn X))).trans_eq ?_
      ring
    · exact ⟨(mem_filter.1 hX).1,(mem_filter.1 hX).2.1⟩
    · intro X hX
      obtain ⟨hp,hxy,hcon,hbad⟩ := mem_filter.1 hX
      by_cases hzero : ω X = 0
      · simp [b,hzero]
      have hmass := mass_one h hc hm i (mem_polys.1 hp).1 hcon
        ⟨y,Finset.mem_sdiff.2 ⟨hxy, fun h' => fz_act h' (mg_act hy)⟩⟩
      rw [if_neg hbad] at hmass
      have hc' : (0:ℝ) ≤ 2^Dg L := by positivity
      have hweight := (change_weight_exp (L := L) hm1 hu (ha X hzero) _ hc').trans hmass
      unfold b
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (two_absorb (L := L) (Om := Om) (i := i) hm2 _)
          (pow_nonneg hc' _)).trans hweight) (hn X)

end ConformalPhi4.Flow.Bulk
