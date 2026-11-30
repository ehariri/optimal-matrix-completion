import MatrixCompletion.MinimaxFrame

/-! # Square hard instances at every real incoherence level -/
namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical
open scoped BigOperators

private structure RightFrame (n r : ℕ) (lev width : ℝ) where
  V : Mat n r
  gram : V.transpose * V = 1
  leverage : ∀ i, ∑ j, (V i j)^2 ≤ lev
  width_le : ∀ k, ((univ.filter (fun i => V i k ≠ 0)).card : ℝ) ≤ width

/-- Disjoint normalized support blocks, with zero rows in the unused coordinates. -/
private theorem block_frame {n r s : ℕ} (hs : 0 < s) (fit : r*s ≤ n) :
    Nonempty (RightFrame n r (1/(s:ℝ)) s) := by
  classical
  let e : ((Fin r × Fin s) ⊕ Fin (n-r*s)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp; omega)
  let c := √(1/(s:ℝ))
  have sq : c^2 = 1/(s:ℝ) := Real.sq_sqrt (by positivity)
  let R : ((Fin r × Fin s) ⊕ Fin (n-r*s)) → Fin r → ℝ
    | .inl (k,_), j => c * spike k j
    | .inr _, _ => 0
  let V : Mat n r := fun i => R (e.symm i)
  refine ⟨⟨V, ?_, ?_, ?_⟩⟩
  · ext j l
    change (∑ i, R (e.symm i) j * R (e.symm i) l) = _
    rw [e.symm.sum_comp (fun z => R z j * R z l),Fintype.sum_sum_type,Fintype.sum_prod_type]
    by_cases h : j=l
    · subst l; simp [R,spike,← pow_two,sq,hs.ne']
    · simp [R,spike,h,Ne.symm h]
  · intro i
    change (∑ j, (R (e.symm i) j)^2) ≤ _
    cases e.symm i with
    | inl v => simp [R,spike,ite_pow,sq]
    | inr v => simp [R]
  · intro k
    rw [card_filter,e.symm.sum_comp (fun z => if R z k ≠ 0 then 1 else 0),
      Fintype.sum_sum_type,Fintype.sum_prod_type]
    have hc : c ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simp [R,spike,hc]

private theorem right_frame {n r : ℕ} {μ : ℝ} (hr : 0 < r) (room : 4*r ≤ n)
    (hμ : 1 ≤ μ) (cap : μ*r ≤ n) :
    Nonempty (RightFrame n r (μ*r/n) (4*n/(μ*r))) := by
  have hn : 0 < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  have mr : 0 < μ*r := by positivity
  have room' : 4*(r:ℝ) ≤ n := by exact_mod_cast room
  by_cases big : 2 ≤ μ
  · let s := ⌈(n:ℝ)/(μ*r)⌉₊
    have lo : (n:ℝ)/(μ*r) ≤ s := Nat.le_ceil _
    have up : (s:ℝ) < (n:ℝ)/(μ*r)+1 := Nat.ceil_lt_add_one (by positivity)
    have sp : 0 < s := by exact_mod_cast lt_of_lt_of_le (div_pos nr mr) lo
    have half : (n:ℝ)/(μ*r) ≤ n/(2*r) := by
      apply div_le_div_of_nonneg_left nr.le (by positivity)
      exact mul_le_mul_of_nonneg_right big rr.le
    have fit : r*s ≤ n := by
      have aux : (s:ℝ) < n/(2*r)+1 := by linarith
      have mul := (lt_div_iff₀ (show 0 < 2*(r:ℝ) by positivity)).mp
        (show (s:ℝ)-1 < n/(2*r) by linarith)
      exact_mod_cast (show (r:ℝ)*s ≤ n by nlinarith)
    obtain ⟨F⟩ := block_frame sp fit
    refine ⟨⟨F.V,F.gram,fun i => (F.leverage i).trans ?_,fun k => (F.width_le k).trans ?_⟩⟩
    · apply (div_le_div_iff₀ (by exact_mod_cast sp) nr).2
      linarith [(div_le_iff₀ mr).mp lo]
    · have : 1 ≤ (n:ℝ)/(μ*r) := (one_le_div mr).2 cap
      rw [mul_div_assoc]; linarith
  · obtain ⟨F⟩ := equal_frame hr room
    refine ⟨⟨F.U,F.gram,fun i => (F.leverage i).trans ?_,fun k => (F.width_le k).trans ?_⟩⟩
    · exact div_le_div_of_nonneg_right (by nlinarith) nr.le
    · rw [one_div_div]
      have u : (n:ℝ)/r+4 ≤ 2*n/r := by
        apply (le_div_iff₀ rr).2
        rw [add_mul,div_mul_cancel₀ _ rr.ne']; linarith
      refine u.trans ((div_le_div_iff₀ rr mr).2 ?_)
      nlinarith only [mul_nonneg (show 0 ≤ 2-μ by linarith) (mul_nonneg nr.le rr.le)]

theorem hard_instance {n r : ℕ} {μ : ℝ} (hr : 0 < r) (room : 4*r ≤ n)
    (hμ : 1 ≤ μ) (cap : μ*r ≤ n) :
    ∃ (M : Mat n n) (S : CompactSVD M r), Incoherent S μ ∧
      ∃ (active : Finset (Fin n)) (cols : Fin n → Finset (Fin n)),
        n ≤ 2*active.card ∧ (∀ i ∈ active, ∃ j, M i j ≠ 0) ∧
        (∀ i ∈ active, ∀ j ∉ cols i, M i j = 0) ∧
        ∀ i ∈ active, ((cols i).card : ℝ) ≤ 4*n/(μ*r) := by
  classical
  obtain ⟨F⟩ := equal_frame hr room
  obtain ⟨G⟩ := right_frame hr room hμ cap
  let M := F.U * G.V.transpose
  let S : CompactSVD M r := ⟨F.U,G.V,fun _ => 1,F.gram,G.gram,fun _ => one_pos,by simp [M]⟩
  let cols (i : Fin n) := univ.filter fun j => M i j ≠ 0
  refine ⟨M,S,⟨fun i => (F.leverage i).trans (div_le_div_of_nonneg_right
    (by nlinarith [show (0:ℝ) ≤ r by positivity]) (by positivity)),G.leverage⟩,
    F.active,cols,F.many,?_,?_,?_⟩
  · intro i hi
    obtain ⟨k,c,hc,h⟩ := F.pureRow i hi
    have atij (j) : M i j = c * G.V j k := by simp [M,Matrix.mul_apply,h,spike,mul_ite,ite_mul]
    have col : ∃ j, G.V j k ≠ 0 := by
      by_contra! z
      have g := congrFun (congrFun G.gram k) k
      simp [Matrix.mul_apply,z] at g
    obtain ⟨j,hj⟩ := col
    exact ⟨j,atij j ▸ mul_ne_zero hc hj⟩
  · intro i _ j hj
    simpa [cols] using hj
  · intro i hi
    obtain ⟨k,c,hc,h⟩ := F.pureRow i hi
    have sub : cols i ⊆ univ.filter (fun j => G.V j k ≠ 0) := by
      intro j hj
      simpa [cols,M,Matrix.mul_apply,h,spike,mul_ite,ite_mul,hc] using hj
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (G.width_le k)

end
end MatrixCompletion.Minimax
