import MatrixCompletion.MinimaxLowerBound
import PaperMinimax

/-! # Equivalence of the independent specification and the released minimax theorem -/
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace IndependentMinimaxAudit
open MatrixCompletion MatrixCompletion.Minimax

/- Compute the released proposition directly from the declaration in the imported environment. -/
open Lean Elab Term in
elab "releasedMinimaxType" : term => do
  let info ← getConstInfo ``square_minimax_lower_bound
  return info.type

def ReleasedClaim : Prop := releasedMinimaxType

private abbrev productEvents (n : ℕ) : MeasurableSpace (Mat n n) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ))

theorem output_events_agree (n : ℕ) : productEvents n = borel (Mat n n) := by
  change inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ)) = borel (Fin n → Fin n → ℝ)
  exact BorelSpace.measurable_eq

private def transportLaw {X : Type*} {m m' : MeasurableSpace X} (h : m = m')
    (Q : @ProbabilityMeasure X m) : @ProbabilityMeasure X m' := by subst m'; exact Q

private abbrev mass {X : Type*} {m : MeasurableSpace X} (Q : @ProbabilityMeasure X m) (E : Set X) :=
  @Measure.real X m (@ProbabilityMeasure.toMeasure X m Q) E

private theorem transport_mass {X : Type*} {m m' : MeasurableSpace X} (h : m = m')
    (Q : @ProbabilityMeasure X m) (E : Set X) :
    mass (transportLaw h Q) E = mass Q E := by subst m'; rfl

private def observedMask {n : ℕ} (o : PaperMinimax.Observation n) : Sample n n :=
  Finset.univ.filter fun e => (o e.1 e.2).isSome

private def observedValues {n : ℕ} (o : PaperMinimax.Observation n) : Mat n n :=
  fun i j => (o i j).getD 0

theorem mask_of_observation {n : ℕ} (M : Mat n n) (Ω : Sample n n) :
    observedMask (PaperMinimax.observe M Ω) = Ω := by
  ext e; by_cases h : e ∈ Ω <;> simp [observedMask,PaperMinimax.observe,h]

theorem values_of_observation {n : ℕ} (M : Mat n n) (Ω : Sample n n) :
    observedValues (PaperMinimax.observe M Ω) = sampleProj Ω M := by
  ext i j; by_cases h : (i,j) ∈ Ω <;> simp [observedValues,PaperMinimax.observe,sampleProj,h]

theorem observe_projection {n : ℕ} (M : Mat n n) (Ω : Sample n n) :
    PaperMinimax.observe (sampleProj Ω M) Ω = PaperMinimax.observe M Ω := by
  funext i j; by_cases h : (i,j) ∈ Ω <;> simp [PaperMinimax.observe,sampleProj,h]

def toDecoder {n : ℕ} (E : PaperMinimax.Estimator n) : Decoder n :=
  fun Ω X => transportLaw (output_events_agree n).symm (E (PaperMinimax.observe X Ω))

def toEstimator {n : ℕ} (A : Decoder n) : PaperMinimax.Estimator n :=
  fun o => transportLaw (output_events_agree n) (A (observedMask o) (observedValues o))

private theorem error_mass {n : ℕ} (Q : @ProbabilityMeasure (Mat n n) (borel (Mat n n)))
    (M : Mat n n) : mass Q {X | X ≠ M} = 1 - mass Q {M} := by
  letI : MeasurableSpace (Mat n n) := borel (Mat n n)
  letI : BorelSpace (Mat n n) := ⟨rfl⟩
  change Q.toMeasure.real ({M} : Set (Mat n n))ᶜ = _
  rw [measureReal_compl (measurableSet_singleton _), measureReal_univ_eq_one]

theorem mask_mass_agrees {n : ℕ} (p : ℝ) (Ω : Sample n n) :
    PaperMinimax.maskMass p Ω = bernoulliWeight p Ω := rfl

/-- The estimator conversion preserves risk at each input, including for randomized output laws. -/
theorem risk_toDecoder {n : ℕ} (p : ℝ) (E : PaperMinimax.Estimator n) (M : Mat n n) :
    failureRisk p (toDecoder E) M = PaperMinimax.errorProbability p E M := by
  unfold failureRisk PaperMinimax.errorProbability
  apply Finset.sum_congr rfl
  intro Ω _
  change bernoulliWeight p Ω * (1 - mass (transportLaw _ _) {M}) =
    PaperMinimax.maskMass p Ω * mass (E (PaperMinimax.observe M Ω)) {X | X ≠ M}
  rw [transport_mass,observe_projection,error_mass,mask_mass_agrees]

theorem risk_toEstimator {n : ℕ} (p : ℝ) (A : Decoder n) (M : Mat n n) :
    PaperMinimax.errorProbability p (toEstimator A) M = failureRisk p A M := by
  unfold failureRisk PaperMinimax.errorProbability
  apply Finset.sum_congr rfl
  intro Ω _
  change PaperMinimax.maskMass p Ω * mass (toEstimator A (PaperMinimax.observe M Ω)) {X | X ≠ M} =
    bernoulliWeight p Ω * (1 - mass (A Ω (sampleProj Ω M)) {M})
  rw [error_mass,mask_mass_agrees]
  simp only [toEstimator,mask_of_observation,values_of_observation,transport_mass]

/-- A compact SVD with strictly positive singular values witnesses Mathlib's ordinary rank. -/
private theorem compactSVD_rank {m n r : ℕ} {M : Mat m n} (S : CompactSVD M r) :
    M.rank = r := by
  classical
  have diag : (Matrix.diagonal S.σ).rank = r := by
    rw [Matrix.rank_diagonal]
    let e : {i // S.σ i ≠ 0} ≃ Fin r :=
      ⟨Subtype.val, fun i => ⟨i,(S.positive i).ne'⟩, fun _ => rfl, fun _ => rfl⟩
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
      _ = r := diag
  · calc
      r = (Matrix.diagonal S.σ).rank := diag.symm
      _ = (S.U.transpose * M * S.V).rank := congrArg Matrix.rank recover.symm
      _ ≤ M.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem matrix_class_iff {n r : ℕ} (M : Mat n n) (μ : ℝ) :
    (M.rank = r ∧ PaperMinimax.Incoherent M r μ) ↔
    ∃ S : CompactSVD M r, Incoherent S μ := by
  constructor
  · rintro ⟨_,U,V,σ,hσ,hU,hV,hM,hu,hv⟩
    exact ⟨⟨U,V,σ,hU,hV,hσ,hM⟩,hu,hv⟩
  · rintro ⟨S,hu,hv⟩
    exact ⟨compactSVD_rank S,S.U,S.V,S.σ,S.positive,S.orthU,S.orthV,S.reconstruct,hu,hv⟩

/-- Each direction converts the given decoder and transports the *same* matrix witness. -/
theorem statement_iff : PaperMinimax.finiteSquareMinimax ↔ ReleasedClaim := by
  constructor
  · intro h n r μ p hr room hμ cap hp half rate A
    have rp : (0:ℝ) < r := by exact_mod_cast hr
    obtain ⟨M,rank,inc,bound⟩ := h n r μ p hr room hμ ((le_div_iff₀ rp).2 cap) hp
      (le_min half rate) (toEstimator A)
    obtain ⟨S,hi⟩ := (matrix_class_iff M μ).1 ⟨rank,inc⟩
    exact ⟨M,S,hi,(risk_toEstimator p A M) ▸ bound⟩
  · intro h n r μ p hr room hμ cap hp rate E
    have rp : (0:ℝ) < r := by exact_mod_cast hr
    obtain ⟨M,S,hi,bound⟩ := @h n r μ p hr room hμ ((le_div_iff₀ rp).1 cap) hp
      (le_min_iff.mp rate).1 (le_min_iff.mp rate).2 (toDecoder E)
    obtain ⟨rank,inc⟩ := (matrix_class_iff M μ).2 ⟨S,hi⟩
    exact ⟨M,rank,inc,(risk_toDecoder p E M) ▸ bound⟩

theorem paper_theorem : PaperMinimax.finiteSquareMinimax :=
  statement_iff.mpr (@square_minimax_lower_bound)

/-- info: 'IndependentMinimaxAudit.statement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms statement_iff
/-- info: 'IndependentMinimaxAudit.paper_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paper_theorem

end IndependentMinimaxAudit
