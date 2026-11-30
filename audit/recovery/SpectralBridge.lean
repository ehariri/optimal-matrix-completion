import MatrixCompletion

open Matrix MatrixCompletion
open scoped BigOperators
noncomputable section

namespace IndependentAudit

/-- Take the right eigenbasis of XᵀX and scale its images under X.
The columns with zero eigenvalues vanish and can be discarded. -/
theorem compactSVD_from_gram {m n : ℕ} (X : Mat m n)
    (h : (X.transpose * X).IsHermitian) :
    Nonempty (CompactSVD X X.rank) ∧ nuclearNorm X = ∑ j, Real.sqrt (h.eigenvalues j) := by
  classical
  let V : Mat n n := h.eigenvectorUnitary
  let eigenvalue := h.eigenvalues
  let B := X * V
  let Q := {j : Fin n // 0 < eigenvalue j}
  have hn (j : Fin n) : 0 ≤ eigenvalue j := by
    simpa only [eigenvalue, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.eigenvalues_conjTranspose_mul_self_nonneg X j
  have vtv : V.transpose * V = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact unitary.coe_star_mul_self h.eigenvectorUnitary
  have vvt : V * V.transpose = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact unitary.coe_mul_star_self h.eigenvectorUnitary
  have gram : B.transpose * B = Matrix.diagonal eigenvalue := by
    have hd : V.transpose * (X.transpose * X) * V = Matrix.diagonal eigenvalue := by
      simpa [V, eigenvalue, Function.comp_def, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
        h.star_mul_self_mul_eq_diagonal
    simpa only [B, Matrix.transpose_mul, Matrix.mul_assoc] using hd
  have rankB : B.rank = X.rank := by
    refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
    have eq : B * V.transpose = X := by
      change (X * V) * V.transpose = X
      rw [Matrix.mul_assoc, vvt, Matrix.mul_one]
    rw [← eq]
    exact Matrix.rank_mul_le_left _ _
  have cardQ : Fintype.card Q = X.rank := by
    let e : Q ≃ {j : Fin n // eigenvalue j ≠ 0} :=
      ⟨fun j => ⟨j, j.property.ne'⟩,
        fun j => ⟨j, lt_of_le_of_ne (hn j) j.property.symm⟩, fun _ => rfl, fun _ => rfl⟩
    calc
      Fintype.card Q = Fintype.card {j : Fin n // eigenvalue j ≠ 0} := Fintype.card_congr e
      _ = (Matrix.diagonal eigenvalue).rank := (Matrix.rank_diagonal _).symm
      _ = X.rank := by rw [← gram, Matrix.rank_transpose_mul_self, rankB]
  let e : Fin X.rank ≃ Q := (Fintype.equivOfCardEq (cardQ.trans (Fintype.card_fin _).symm)).symm
  let σ (j : Fin X.rank) : ℝ := Real.sqrt (eigenvalue (e j))
  have hp (j : Fin X.rank) : 0 < σ j := Real.sqrt_pos.2 (e j).property
  have hs (j : Fin X.rank) : σ j ^ 2 = eigenvalue (e j) := Real.sq_sqrt (hn _)
  let U₀ : Mat m X.rank := fun i j => B i (e j) / σ j
  let V₀ : Mat n X.rank := fun i j => V i (e j)
  have orthV : V₀.transpose * V₀ = 1 := by
    ext i j
    have ht := congrArg (fun A : Mat n n => A (e i) (e j)) vtv
    have eq : ((e i : Q) : Fin n) = e j ↔ i = j :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun a => (e a).val) h⟩
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, V₀, eq] using ht
  have orthU : U₀.transpose * U₀ = 1 := by
    ext i j
    have ht := congrArg (fun A : Mat n n => A (e i) (e j)) gram
    have eq : ((e i : Q) : Fin n) = e j ↔ i = j :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun a => (e a).val) h⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, eq] at ht
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U₀, div_mul_div_comm,
      ← Finset.sum_div, ht, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, ← hs i, pow_two, div_self (mul_ne_zero (hp i).ne' (hp i).ne')]
    · simp [hij]
  have vanishes (j : Fin n) (hj : ¬ 0 < eigenvalue j) (i : Fin m) : B i j = 0 := by
    have zero : eigenvalue j = 0 := le_antisymm (le_of_not_gt hj) (hn j)
    have hjj := congrArg (fun A : Mat n n => A j j) gram
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, zero] at hjj
    have bound := Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) => mul_self_nonneg (B k j))
      (Finset.mem_univ i)
    rw [hjj] at bound
    nlinarith
  have reconstruct : X = U₀ * Matrix.diagonal σ * V₀.transpose := by
    have eq : X = B * V.transpose := by
      change X = (X * V) * V.transpose
      rw [Matrix.mul_assoc, vvt, Matrix.mul_one]
    ext i j
    calc
      X i j = ∑ k : Fin n, B i k * V j k := congrArg (fun A : Mat m n => A i j) eq
      _ = ∑ k : Q, B i k * V j k := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun k => 0 < eigenvalue k) (by simp) (fun k => B i k * V j k)]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        rw [vanishes k (by simpa using hk), zero_mul]
      _ = ∑ k : Fin X.rank, B i (e k) * V j (e k) := (Equiv.sum_comp e _).symm
      _ = _ := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        simp only [U₀, V₀, div_mul_cancel₀ _ (hp k).ne']
  let S : CompactSVD X X.rank := ⟨U₀, V₀, σ, orthU, orthV, hp, reconstruct⟩
  refine ⟨⟨S⟩, (CandesRecht.nuclearNorm_eq_sum_singularValues S).trans ?_⟩
  change ∑ k : Fin X.rank, Real.sqrt (eigenvalue (e k)) = ∑ j, Real.sqrt (eigenvalue j)
  rw [Equiv.sum_comp e (fun k : Q => Real.sqrt (eigenvalue k)),
    ← Finset.sum_subtype (Finset.univ.filter fun k => 0 < eigenvalue k)
    (by simp) (fun k => Real.sqrt (eigenvalue k))]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  rw [le_antisymm (le_of_not_gt (by simpa using hk)) (hn k), Real.sqrt_zero]

end IndependentAudit
