import ConformalPhi4.WardLayerGas

/-! 固定层的实际体活动度给出 GasLog.HypR。只在一个层上求和，邻接数为 27。 -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling Step GasLog Cluster Classical
noncomputable section
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {L i : ℕ} {Λ : Finset Blk}

lemma finite_pinned {b : Finset Blk → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hs : polymerNorm L i 0 (fun X => ENNReal.ofReal |b X|) ≤ ENNReal.ofReal C)
    (hΛ : ∀ x ∈ Λ, x.lev = i) (hn : ∀ X, ¬ Conn (Tch L) X → b X = 0) {x : Blk} (hx : x ∈ Λ) :
    ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), ((L:ℝ)^5)^Y.card * |b Y| ≤ C := by
  classical
  let S := (Λ.powerset.filter (fun Y => x ∈ Y)).filter (Conn (Tch L))
  let A := {Y : Finset Blk // IsPoly L i Y ∧ x ∈ Y}
  let f (Y : A) := polymerWeight L 0 Y.val * ENNReal.ofReal |b Y.val|
  let g : S → A := fun Y => ⟨Y.val,⟨(mem_filter.mp Y.property).2,
    fun y hy => hΛ y (mem_powerset.mp (mem_filter.mp (mem_filter.mp Y.property).1).1 hy)⟩,
    (mem_filter.mp (mem_filter.mp Y.property).1).2⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun Y : A => Y.val) h)
  have hle : ∑' Y : A, f Y ≤ ENNReal.ofReal C :=
    le_trans (le_iSup (fun y : {y : Blk // y.lev = i} =>
      ∑' Z : {Z : Finset Blk // IsPoly L i Z ∧ y.val ∈ Z},
        polymerWeight L 0 Z.val * ENNReal.ofReal |b Z.val|) ⟨x,hΛ x hx⟩) hs
  rw [← sum_filter_of_ne (p := Conn (Tch L)) (by
    intro Y _ h
    exact Classical.byContradiction fun h' => h (by rw [hn _ h',abs_zero,mul_zero]))]
  apply (ENNReal.ofReal_le_ofReal_iff hc).mp
  have h := (ENNReal.sum_le_tsum (f := f) (S.attach.image g)).trans hle
  rw [sum_image (fun _ _ _ _ h => hg h)] at h
  refine le_trans (le_of_eq ?_) h
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← sum_attach]
  refine sum_congr rfl fun Y _ => ?_
  change ENNReal.ofReal _ = polymerWeight L 0 Y.val * ENNReal.ofReal |b Y.val|
  rw [ENNReal.ofReal_mul (by positivity),polymerWeight,zero_mul,Real.rpow_zero,one_mul,pow_mul]

namespace Orbit
variable (O : Orbit P e)

def gasActivity (X : Finset Blk) := O.bulk.K X 0 * ∏ x ∈ X, Real.exp (O.bulk.V x 0)

theorem gas_zero (X : Finset Blk) (hn : ¬ Conn (Tch P.L) X) : O.gasActivity X = 0 := by
  have h := O.K_zero X (by rintro ⟨_,_,hc⟩; exact hn hc.1)
  change O.K X 0 * _ = 0
  rw [h]; exact zero_mul _

theorem layer_hyp (he : P.A*e ≤ 1) (hv : P.coeff * e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hΛ : ∀ x ∈ Λ, x.lev = i) :
    HypR (Tch P.L) Λ 27 (fun Y _ => (O.gasActivity Y : ℂ)) (fun Y => |O.gasActivity Y|)
      (P.zeroCoeff*e^2) 4096 := by
  have hn (X) (hx : ¬ Conn (Tch P.L) X) : O.bulk.K X 0 = 0 := by
    change O.K X 0 = 0
    rw [O.K_zero X (by rintro ⟨_,_,hc⟩; exact hx hc.1)]
    rfl
  have hp := P.zeroCoeff_pos
  refine ⟨tch_refl P.odd.pos, fun _ _ => tch_symm, uniform_degree P.odd.pos hΛ,
    fun _ => Jet.d2at_const _ _, fun Y _ => ?_, fun x hx => ?_,hsmall,by norm_num⟩
  · rw [Jet.J_const,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (finite_pinned (by positivity) (O.zero_polymer he i) hΛ hn hx)
  refine sum_le_sum fun Y _ => ?_
  have hprod : |∏ x ∈ Y, Real.exp (O.bulk.V x 0)| ≤ 2^Y.card := by
    rw [abs_of_pos (prod_pos (fun _ _ => Real.exp_pos _)),← prod_const]
    exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun x _ =>
      (Real.exp_le_exp.mpr ((le_abs_self _).trans ((O.V_zero x).trans hv))).trans_eq
        (Real.exp_log zero_lt_two)
  rw [gasActivity,abs_mul,mul_left_comm, mul_comm _ |O.bulk.K Y 0|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (4096 * 2^27:ℝ)^Y.card)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((show (4096:ℝ) * 2^27 * 2 ≤ 65536^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) P.large _)) _

end Orbit
end
end ConformalPhi4.BMS
