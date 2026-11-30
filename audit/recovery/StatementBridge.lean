import PaperStatement
import ReleasedStatement
import SpectralBridge

open scoped BigOperators
noncomputable section

namespace IndependentAudit
open MatrixCompletion


private theorem compactSVD_rank {m n r : ℕ} {M : Mat m n}
    (S : CompactSVD M r) : M.rank = r := by
  classical
  have diagonalRank : (Matrix.diagonal S.σ).rank = r := by
    rw [Matrix.rank_diagonal]
    let e : {i // S.σ i ≠ 0} ≃ Fin r :=
      ⟨Subtype.val, fun i => ⟨i, (S.positive i).ne'⟩, fun _ => rfl, fun _ => rfl⟩
    simpa using Fintype.card_congr e
  have recover : S.U.transpose * M * S.V = Matrix.diagonal S.σ := by
    calc
      _ = S.U.transpose * (S.U * Matrix.diagonal S.σ * S.V.transpose) * S.V :=
        congrArg (fun X => S.U.transpose * X * S.V) S.reconstruct
      _ = _ := by
        rw [← Matrix.mul_assoc (S.U.transpose) (S.U * Matrix.diagonal S.σ) S.V.transpose,
          ← Matrix.mul_assoc (S.U.transpose) S.U, S.orthU, Matrix.one_mul,
          Matrix.mul_assoc, S.orthV, Matrix.mul_one]
  apply le_antisymm
  · calc
      M.rank = (S.U * Matrix.diagonal S.σ * S.V.transpose).rank :=
        congrArg Matrix.rank S.reconstruct
      _ ≤ (Matrix.diagonal S.σ).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = r := diagonalRank
  · calc
      r = (Matrix.diagonal S.σ).rank := diagonalRank.symm
      _ = (S.U.transpose * M * S.V).rank := congrArg Matrix.rank recover.symm
      _ ≤ M.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem incoherence_iff {m n r : ℕ} (M : Mat m n) (μ : ℝ) :
    MatrixCompletionPaperStatement.Incoherent M r μ ↔ ∃ S : CompactSVD M r, Incoherent S μ := by
  constructor
  · rintro ⟨U,V,σ,hU,hV,hσ,hM,hrow,hcol⟩
    exact ⟨⟨U,V,σ,hU,hV,hσ,hM⟩, hrow, hcol⟩
  · rintro ⟨S,hrow,hcol⟩
    exact ⟨S.U,S.V,S.σ,S.orthU,S.orthV,S.positive,S.reconstruct,hrow,hcol⟩

/-- Equality holds on every feasible competitor, including matrices of rank zero. -/
theorem nuclear_norm_agrees {m n : ℕ} (X : Mat m n) : nuclearNorm X = MatrixCompletionPaperStatement.nuclearNorm X := by
  obtain ⟨_, eq⟩ := compactSVD_from_gram X
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_transpose_mul_self X)
  exact eq

/-- The Boolean masks in the paper specification enumerate the same outcomes as finite sets. -/
def maskEquiv (m n : ℕ) : Sample m n ≃ MatrixCompletionPaperStatement.ObservationMask m n where
  toFun Ω e := decide (e ∈ Ω)
  invFun ω := Finset.univ.filter (fun e => ω e = true)
  left_inv Ω := by ext; simp
  right_inv ω := by funext e; cases h : ω e <;> simp [h]

theorem feasible_agrees {m n : ℕ} (Ω : Sample m n) (M X : Mat m n) :
    X ∈ MatrixCompletionPaperStatement.feasibleSet M (maskEquiv m n Ω) ↔ AgreesOn Ω X M := by
  constructor
  · intro h e he
    exact h e.1 e.2 (by simpa [maskEquiv] using he)
  · intro h i j observed
    exact h (i,j) (by simpa [maskEquiv] using observed)

theorem recovery_event_agrees {m n : ℕ} (Ω : Sample m n) (M : Mat m n) :
    MatrixCompletionPaperStatement.IsUniqueNuclearNormMinimizer M (maskEquiv m n Ω) ↔ UniqueRecovery Ω M := by
  let A := MatrixCompletionPaperStatement.feasibleSet M (maskEquiv m n Ω)
  have feasible : ∀ X, X ∈ A ↔ AgreesOn Ω X M := feasible_agrees Ω M
  change (M ∈ A ∧ IsMinOn MatrixCompletionPaperStatement.nuclearNorm A M ∧
    ∀ X ∈ A, IsMinOn MatrixCompletionPaperStatement.nuclearNorm A X → X = M) ↔ UniqueRecovery Ω M
  simp only [isMinOn_iff, ← nuclear_norm_agrees]
  constructor
  · rintro ⟨_, minimal, unique⟩ X hX hne
    apply lt_of_not_ge
    intro hx
    exact hne (unique X ((feasible X).2 hX)
      (fun Y hY => hx.trans (minimal Y hY)))
  · intro recover
    have hM : M ∈ A := (feasible M).2 (fun _ _ => rfl)
    refine ⟨hM, ?_, ?_⟩
    · intro X hX
      by_cases h : X = M
      · subst X; exact le_rfl
      · exact (recover X ((feasible X).1 hX) h).le
    · intro X hX minimal
      by_contra h
      exact (not_lt_of_ge (minimal M hM)) (recover X ((feasible X).1 hX) h)

theorem mask_mass_agrees {m n : ℕ} (p : ℝ) (Ω : Sample m n) :
    bernoulliWeight p Ω = MatrixCompletionPaperStatement.bernoulliMaskWeight p (maskEquiv m n Ω) := by
  classical
  have included : (Finset.univ : Finset (Entry m n)).filter (fun e => e ∈ Ω) = Ω := by
    ext; simp
  have excluded : (Finset.univ : Finset (Entry m n)).filter (fun e => e ∉ Ω) =
      Finset.univ \ Ω := by ext; simp
  unfold MatrixCompletionPaperStatement.bernoulliMaskWeight
  simp only [maskEquiv, Equiv.coe_fn_mk, decide_eq_true_eq]
  rw [Finset.prod_ite, included, excluded, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ Ω)]
  simp [bernoulliWeight, Entry]

theorem recovery_probability_agrees {m n : ℕ} (M : Mat m n) (p : ℝ) :
    MatrixCompletionPaperStatement.recoveryProbability M p = successProbability p M := by
  classical
  unfold MatrixCompletionPaperStatement.recoveryProbability
  rw [Finset.sum_filter, ← (maskEquiv m n).sum_comp]
  simp only [successProbability, eventProbability, recovery_event_agrees, mask_mass_agrees]

private theorem inverse_cube (m n : ℕ) :
    Real.rpow ((m : ℝ) + n) (-(3 : ℝ)) = (((m : ℝ) + n)^3)⁻¹ := by
  simpa only [Real.rpow_ofNat] using
    (Real.rpow_neg (by positivity : 0 ≤ (m : ℝ) + n) (3 : ℝ))

/-- The independently written claim and the exact quantitative released claim
imply each other. In particular, the paper's explicit rank condition is redundant
given the positive compact SVD contained in its incoherence hypothesis. -/
theorem statement_iff : MatrixCompletionPaperStatement.Claim ↔ ReleasedClaim := by
  unfold MatrixCompletionPaperStatement.Claim ReleasedClaim
  simp only [Nat.cast_add, Set.mem_Icc, recovery_probability_agrees, inverse_cube]
  constructor
  · intro h m n r M S μ p hm hn hr hμ hp hp' inc rate
    exact h m n r μ M p hm hn hr hμ (compactSVD_rank S)
      ((incoherence_iff M μ).2 ⟨S,inc⟩) ⟨hp,hp'⟩ rate
  · intro h m n r μ M p hm hn hr hμ _ inc hp rate
    obtain ⟨S, hS⟩ := (incoherence_iff M μ).1 inc
    exact h m n r M S μ p hm hn hr hμ hp.1 hp.2 hS rate

theorem paper_theorem : MatrixCompletionPaperStatement.Claim := statement_iff.mpr released_exact_constants

/-- info: 'IndependentAudit.paper_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paper_theorem

end IndependentAudit
