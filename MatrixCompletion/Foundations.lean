import Mathlib

/-! # Exact matrix completion under independent entry sampling

Definitions of the recovery event, sampling law, incoherence assumptions,
and spectral duality used in the proof of the single-log recovery theorem.
-/

namespace MatrixCompletion

open scoped BigOperators
noncomputable section

abbrev Mat (n₁ n₂ : ℕ) := Matrix (Fin n₁) (Fin n₂) ℝ
abbrev Entry (n₁ n₂ : ℕ) := Fin n₁ × Fin n₂
abbrev Sample (n₁ n₂ : ℕ) := Finset (Entry n₁ n₂)

/-- A compact SVD with exactly `r` positive singular values. -/
structure CompactSVD {n₁ n₂ : ℕ} (M : Mat n₁ n₂) (r : ℕ) where
  U : Mat n₁ r
  V : Mat n₂ r
  σ : Fin r → ℝ
  orthU : U.transpose * U = 1
  orthV : V.transpose * V = 1
  positive : ∀ k, 0 < σ k
  reconstruct : M = U * Matrix.diagonal σ * V.transpose

variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

/-- Row leverage bounds for the left and right singular subspaces. -/
def Incoherent (S : CompactSVD M r) (μ : ℝ) : Prop :=
  (∀ i, (∑ k, (S.U i k) ^ 2) ≤ μ * r / n₁) ∧
  (∀ j, (∑ k, (S.V j k) ^ 2) ≤ μ * r / n₂)

def frobeniusInner (A B : Mat n₁ n₂) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

def frobeniusNorm (A : Mat n₁ n₂) : ℝ :=
  Real.sqrt (frobeniusInner A A)

/-- The induced Euclidean operator norm is at most `b`. -/
def OperatorNormLE (A : Mat n₁ n₂) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x : Fin n₂ → ℝ,
    (∑ i, (∑ j, A i j * x j) ^ 2) ≤ b ^ 2 * ∑ j, (x j) ^ 2

/-- Dual of the spectral norm with respect to the Frobenius pairing. -/
def nuclearNorm (M : Mat n₁ n₂) : ℝ :=
  sSup {z : ℝ | ∃ A : Mat n₁ n₂, OperatorNormLE A 1 ∧ z = frobeniusInner A M}

def sampleProj (Ω : Sample n₁ n₂) (A : Mat n₁ n₂) : Mat n₁ n₂ :=
  fun i j => if (i, j) ∈ Ω then A i j else 0

def AgreesOn (Ω : Sample n₁ n₂) (X M : Mat n₁ n₂) : Prop :=
  ∀ e ∈ Ω, X e.1 e.2 = M e.1 e.2

/-- Every other matrix consistent with the observations has larger nuclear norm. -/
def UniqueRecovery (Ω : Sample n₁ n₂) (M : Mat n₁ n₂) : Prop :=
  ∀ X, AgreesOn Ω X M → X ≠ M → nuclearNorm M < nuclearNorm X

theorem uniqueRecovery_univ (M : Mat n₁ n₂) : UniqueRecovery Finset.univ M :=
  fun _ hA hNe => (hNe (Matrix.ext fun i j => hA (i, j) (Finset.mem_univ _))).elim

/-- Probability mass of this particular mask under independent Bernoulli(p) draws. -/
def bernoulliWeight (p : ℝ) (Ω : Sample n₁ n₂) : ℝ :=
  p ^ Ω.card * (1 - p) ^ (n₁ * n₂ - Ω.card)

theorem bernoulliWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (Ω : Sample n₁ n₂) :
    0 ≤ bernoulliWeight p Ω :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem sum_bernoulliWeight (p : ℝ) : ∑ Ω : Sample n₁ n₂, bernoulliWeight p Ω = 1 := by
  simpa [bernoulliWeight, Entry, add_sub_cancel] using
    Fintype.sum_pow_mul_eq_add_pow (Entry n₁ n₂) p (1 - p)

def eventProbability (p : ℝ) (E : Sample n₁ n₂ → Prop) : ℝ := by
  classical
  exact ∑ Ω : Sample n₁ n₂, if E Ω then bernoulliWeight p Ω else 0

def successProbability (p : ℝ) (M : Mat n₁ n₂) : ℝ :=
  eventProbability p (fun Ω => UniqueRecovery Ω M)

def tangentProj (S : CompactSVD M r) (X : Mat n₁ n₂) : Mat n₁ n₂ :=
  let P := S.U * S.U.transpose; let Q := S.V * S.V.transpose; P * X + X * Q - P * X * Q

def tangentPerpProj (S : CompactSVD M r) (X : Mat n₁ n₂) : Mat n₁ n₂ :=
  X - tangentProj S X

namespace Recht

theorem tangentPerp_factor (S : CompactSVD M r) (X : Mat n₁ n₂) :
    tangentPerpProj S X = (1 - S.U * S.U.transpose) * X * (1 - S.V * S.V.transpose) := by
  simp only [tangentPerpProj, tangentProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel

end Recht

def bernoulliSample (p : ℝ) (Ω : Sample n₁ n₂) (Z : Mat n₁ n₂) : Mat n₁ n₂ :=
  p⁻¹ • sampleProj Ω Z

def tangentProjectionHom (S : CompactSVD M r) : Mat n₁ n₂ →ₗ[ℝ] Mat n₁ n₂ where
  toFun := tangentProj S
  map_add' _ _ := by simp only [tangentProj, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ _ := by simp only [tangentProj, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, RingHom.id_apply]

def tangentError (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) (Z : Mat n₁ n₂) :=
  tangentProj S (bernoulliSample p Ω Z) - tangentProj S Z

namespace Chen

theorem sign_row_energy (S : CompactSVD M r) (i : Fin n₁) :
    ∑ j, ((S.U * S.V.transpose) i j)^2 = ∑ k, (S.U i k)^2 := by
  have gram : (S.U * S.V.transpose) * (S.U * S.V.transpose).transpose = S.U * S.U.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S.V.transpose, S.orthV, Matrix.one_mul]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using congrFun (congrFun gram i) i

end Chen

/-! ## Spectral duality and the nuclear-norm perturbation inequality -/

theorem tangentProj_idem (S : CompactSVD M r) (Z : Mat n₁ n₂) :
    tangentProj S (tangentProj S Z) = tangentProj S Z := by
  let P := S.U * S.U.transpose; let Q := S.V * S.V.transpose
  have hP (X : Mat n₁ n₂) : P * (P * X) = P * X := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc S.U, ← Matrix.mul_assoc S.U.transpose, S.orthU, Matrix.one_mul]
  have hQ : Q * Q = Q := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.V.transpose, S.orthV, Matrix.one_mul]
  change P * (P * Z + Z * Q - P * Z * Q) + (P * Z + Z * Q - P * Z * Q) * Q -
    P * (P * Z + Z * Q - P * Z * Q) * Q = P * Z + Z * Q - P * Z * Q
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hP, hQ]; abel

theorem operatorNormLE_zero {b : ℝ} (hb : 0 ≤ b) : OperatorNormLE (0 : Mat n₁ n₂) b :=
  ⟨hb, fun _ => by simpa using mul_nonneg (sq_nonneg b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

private theorem dualValues_nonempty (Z : Mat n₁ n₂) :
    {z : ℝ | ∃ A : Mat n₁ n₂, OperatorNormLE A 1 ∧ z = frobeniusInner A Z}.Nonempty :=
  ⟨_, 0, operatorNormLE_zero zero_le_one, rfl⟩

theorem pairing_le_nuclearNorm {A : Mat n₁ n₂} (hA : OperatorNormLE A 1) (Z : Mat n₁ n₂) :
    frobeniusInner A Z ≤ nuclearNorm Z := by
  refine le_csSup ⟨∑ i, ∑ j, |Z i j|, ?_⟩ ⟨A, hA, rfl⟩
  rintro _ ⟨B, hB, rfl⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hcol := hB.2 (fun k => if k = j then 1 else 0)
  simp [mul_ite, ite_pow] at hcol
  have unit := (sq_le_one_iff_abs_le_one _).mp
    ((Finset.single_le_sum (fun k _ => sq_nonneg (B k j)) (Finset.mem_univ i)).trans hcol)
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) unit))

theorem pairing_le_of_bound {A : Mat n₁ n₂} {t : ℝ} (hb : OperatorNormLE A t)
    (ht : 0 < t) (Z : Mat n₁ n₂) : frobeniusInner A Z ≤ t * nuclearNorm Z := by
  have hu : OperatorNormLE (t⁻¹ • A) 1 := ⟨zero_le_one, fun x => by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_pow, inv_pow, one_pow, one_mul]
    exact (inv_mul_le_iff₀ (pow_pos ht 2)).mpr (hb.2 x)⟩
  have h := pairing_le_nuclearNorm hu Z
  simp only [frobeniusInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
  exact (inv_mul_le_iff₀ ht).mp h

namespace CandesRecht

open Matrix

private def energy {n : ℕ} (x : Fin n → ℝ) := dotProduct x x
private theorem energy_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ energy x := by
  unfold energy dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem frame_pair {n k : ℕ} (U : Mat n k) (a : Fin k → ℝ) (x : Fin n → ℝ) :
    dotProduct (U *ᵥ a) x = dotProduct a (U.transpose *ᵥ x) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem frame_block_energy {n k : ℕ} (U : Mat n k) (hU : U.transpose * U = 1)
    (a : Fin k → ℝ) (x : Fin n → ℝ) :
    energy (U *ᵥ a + (x - U *ᵥ (U.transpose *ᵥ x))) = energy a + energy (x - U *ᵥ (U.transpose *ᵥ x)) := by
  let z := x - U *ᵥ (U.transpose *ᵥ x)
  have hz : U.transpose *ᵥ z = 0 := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_mulVec _ U.transpose U, hU, Matrix.one_mulVec, sub_self]
  have ha : energy (U *ᵥ a) = energy a := by
    simp only [energy, frame_pair, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hc : dotProduct (U *ᵥ a) z = 0 := by rw [frame_pair, hz, dotProduct_zero]
  change energy (U *ᵥ a + z) = _; unfold energy at ha ⊢
  rw [add_dotProduct, dotProduct_add, dotProduct_add, ha, hc, dotProduct_comm z, hc]; ring

private theorem unit_completion (S : CompactSVD M r) {A : Mat n₁ n₂} (hA : OperatorNormLE A 1) :
    OperatorNormLE (S.U * S.V.transpose + tangentPerpProj S A) 1 := by
  refine ⟨by norm_num, fun x => ?_⟩
  suffices he : energy ((S.U * S.V.transpose + tangentPerpProj S A) *ᵥ x) ≤ energy x by
    simpa [energy, dotProduct, Matrix.mulVec, pow_two] using he
  let v := S.V.transpose *ᵥ x; let z := x - S.V *ᵥ v; let y := A *ᵥ z
  have hV : energy x = energy v + energy z := by
    simpa only [v, z, add_sub_cancel] using frame_block_energy S.V S.orthV v x
  have hU : energy y = energy (S.U.transpose *ᵥ y) + energy (y - S.U *ᵥ (S.U.transpose *ᵥ y)) := by
    simpa only [add_sub_cancel] using frame_block_energy S.U S.orthU (S.U.transpose *ᵥ y) y
  have hy : energy y ≤ energy z := by simpa [energy, dotProduct, Matrix.mulVec, pow_two] using hA.2 z
  rw [Recht.tangentPerp_factor, Matrix.add_mulVec]
  simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  change energy (S.U *ᵥ v + (y - S.U *ᵥ (S.U.transpose *ᵥ y))) ≤ energy x
  rw [frame_block_energy _ S.orthU, hV]; linarith [energy_nonneg (S.U.transpose *ᵥ y)]

private theorem svd_pairing (S : CompactSVD M r) (A : Mat n₁ n₂) :
    frobeniusInner A M = ∑ k, S.σ k * (S.U.transpose * (A * S.V)) k k := by
  change (A * M.transpose).trace = _; conv_lhs => rw [S.reconstruct]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc (A * S.V), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, mul_comm]

private theorem sign_pairing (S : CompactSVD M r) :
    frobeniusInner (S.U * S.V.transpose) M = ∑ k, S.σ k := by
  rw [svd_pairing S, Matrix.mul_assoc, S.orthV, Matrix.mul_one, S.orthU]
  simp only [Matrix.one_apply_eq, mul_one]

/-- The dual definition of the nuclear norm equals the sum of the compact SVD's singular values. -/
theorem nuclearNorm_eq_sum_singularValues (S : CompactSVD M r) : nuclearNorm M = ∑ k, S.σ k := by
  have hunit := unit_completion S (operatorNormLE_zero (n₁ := n₁) (n₂ := n₂) zero_le_one)
  simp only [tangentPerpProj, show tangentProj S 0 = 0 from (tangentProjectionHom S).map_zero, sub_self, add_zero] at hunit
  refine le_antisymm (csSup_le (dualValues_nonempty M) ?_) ((sign_pairing S).ge.trans (pairing_le_nuclearNorm hunit M))
  rintro _ ⟨A, hA, rfl⟩; rw [svd_pairing S]
  refine Finset.sum_le_sum fun k _ => ?_
  let u := fun i => S.U i k; let v := fun j => S.V j k; let y := A *ᵥ v
  have hu : energy u = 1 := by simpa [energy, dotProduct, Matrix.mul_apply] using congrFun (congrFun S.orthU k) k
  have hv : energy v = 1 := by simpa [energy, dotProduct, Matrix.mul_apply] using congrFun (congrFun S.orthV k) k
  have hy : energy y ≤ 1 := (by simpa [energy, dotProduct, Matrix.mulVec, pow_two] using hA.2 v : energy y ≤ energy v).trans hv.le
  have h := energy_nonneg (u - y)
  simp only [energy, sub_dotProduct, dotProduct_sub, dotProduct_comm y u] at h hu hy
  exact mul_le_of_le_one_right (S.positive k).le (show dotProduct u y ≤ 1 by linarith)

private theorem perp_selfAdjoint (S : CompactSVD M r) (A B : Mat n₁ n₂) :
    frobeniusInner (tangentPerpProj S A) B = frobeniusInner A (tangentPerpProj S B) := by
  change (tangentPerpProj S A * B.transpose).trace = (A * (tangentPerpProj S B).transpose).trace
  simp only [Recht.tangentPerp_factor, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (1 - S.U * S.U.transpose)]; simp only [Matrix.mul_assoc]

private theorem perp_idem (S : CompactSVD M r) (A : Mat n₁ n₂) :
    tangentPerpProj S (tangentPerpProj S A) = tangentPerpProj S A := by
  change A - tangentProj S A - (tangentProjectionHom S) (A - tangentProj S A) = _
  rw [map_sub]; simp [tangentProjectionHom, tangentProj_idem, tangentPerpProj]

theorem nuclearNorm_add_lower (S : CompactSVD M r) (H : Mat n₁ n₂) :
    nuclearNorm M + frobeniusInner (S.U * S.V.transpose) H + nuclearNorm (tangentPerpProj S H) ≤
      nuclearNorm (M + H) := by
  have hM := (nuclearNorm_eq_sum_singularValues S).trans (sign_pairing S).symm
  suffices key : nuclearNorm (tangentPerpProj S H) ≤ nuclearNorm (M+H) - nuclearNorm M -
      frobeniusInner (S.U * S.V.transpose) H by linarith
  refine csSup_le (dualValues_nonempty _) ?_
  rintro _ ⟨W, hW, rfl⟩
  have perpM : tangentPerpProj S M = 0 := by
    have hu : (1 - S.U * S.U.transpose) * S.U = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, S.orthU, Matrix.mul_one, sub_self]
    rw [Recht.tangentPerp_factor]; conv_lhs => enter [1, 2]; rw [S.reconstruct]
    simp only [← Matrix.mul_assoc, hu, Matrix.zero_mul]
  have hw := pairing_le_nuclearNorm (unit_completion S hW) (M+H)
  have split (A B : Mat n₁ n₂) : frobeniusInner (A+B) (M+H) = frobeniusInner A M +
      frobeniusInner A H + (frobeniusInner B M + frobeniusInner B H) := by
    simp only [frobeniusInner, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring
  rw [split, perp_selfAdjoint S W M, perpM, perp_selfAdjoint S W H,
    show frobeniusInner W 0 = 0 by simp [frobeniusInner]] at hw
  linarith

end CandesRecht

/-! ## Leverage of a single entry in the tangent space -/

theorem frobeniusNorm_sq (Z : Mat n₁ n₂) : frobeniusNorm Z ^ 2 = frobeniusInner Z Z :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem abs_frobeniusInner_le (A B : Mat n₁ n₂) :
    |frobeniusInner A B| ≤ frobeniusNorm A * frobeniusNorm B := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change frobeniusInner A B ^ 2 ≤ (frobeniusNorm A * frobeniusNorm B) ^ 2
  rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq]
  simpa only [Fintype.sum_prod_type, sq, frobeniusInner] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e : Entry n₁ n₂ => A e.1 e.2) (fun e => B e.1 e.2)

theorem tangentProj_selfAdjoint (S : CompactSVD M r) (A B : Mat n₁ n₂) :
    frobeniusInner (tangentProj S A) B = frobeniusInner A (tangentProj S B) := by
  have h := CandesRecht.perp_selfAdjoint S A B
  simp only [tangentPerpProj, frobeniusInner, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith

theorem projectedEntry_pairing (S : CompactSVD M r) (i : Fin n₁) (j : Fin n₂) (Z : Mat n₁ n₂) :
    frobeniusInner (tangentProj S (Matrix.single i j 1)) Z = tangentProj S Z i j := by
  rw [tangentProj_selfAdjoint]; simp [frobeniusInner, Matrix.single, ite_and, ite_mul]

theorem projectedEntry_energy_le (S : CompactSVD M r) {μ : ℝ} (hμ : Incoherent S μ)
    (i : Fin n₁) (j : Fin n₂) :
    frobeniusNorm (tangentProj S (Matrix.single i j 1)) ^ 2 ≤ μ * r / n₁ + μ * r / n₂ := by
  rw [frobeniusNorm_sq, projectedEntry_pairing, tangentProj_idem]
  have key : tangentProj S (Matrix.single i j 1) i j = (∑ k, S.U i k ^ 2) + (∑ k, S.V j k ^ 2) -
      (∑ k, S.U i k ^ 2) * ∑ k, S.V j k ^ 2 := by
    simp [tangentProj, Matrix.mul_apply, Matrix.single, ite_and, pow_two]
  linarith [hμ.1 i, hμ.2 j, show 0 ≤ (∑ k, S.U i k ^ 2) * ∑ k, S.V j k ^ 2 by positivity]

theorem tangentError_rankOne_sum (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂)
    (Z : Mat n₁ n₂) (hZ : tangentProj S Z = Z) :
    tangentError S p Ω Z = ∑ i, ∑ j,
      (((if (i,j) ∈ Ω then p⁻¹ else 0) - 1) *
        frobeniusInner (tangentProj S (Matrix.single i j 1)) Z) •
          tangentProj S (Matrix.single i j 1) := by
  change tangentProjectionHom S (bernoulliSample p Ω Z) - tangentProjectionHom S Z = _
  rw [← map_sub, Matrix.matrix_eq_sum_single (bernoulliSample p Ω Z - Z)]; simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [projectedEntry_pairing, hZ]
  change _ = _ • tangentProjectionHom S _; rw [← map_smul, Matrix.smul_single]
  by_cases he : (i, j) ∈ Ω <;> simp [bernoulliSample, sampleProj, he, sub_mul]

/-! ## The tangent sampling operator -/
namespace SampleReuse

def tangentSpace (S : CompactSVD M r) : Submodule ℝ (Mat n₁ n₂) where
  carrier := {Z | tangentProj S Z = Z}
  zero_mem' := (tangentProjectionHom S).map_zero
  add_mem' hA hB := ((tangentProjectionHom S).map_add _ _).trans (congrArg₂ (· + ·) hA hB)
  smul_mem' c _ hZ := ((tangentProjectionHom S).map_smul c _).trans (congrArg (c • ·) hZ)

def tangentSign (S : CompactSVD M r) : tangentSpace S :=
  ⟨S.U * S.V.transpose, by
    change tangentProj S (S.U * S.V.transpose) = _
    have h : (S.U * S.U.transpose) * (S.U * S.V.transpose) = S.U * S.V.transpose := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.U.transpose, S.orthU, Matrix.one_mul]
    simp only [tangentProj, h, add_sub_cancel_right]⟩

def normalOperator (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) :
    tangentSpace S →ₗ[ℝ] tangentSpace S where
  toFun Z := ⟨tangentProj S (bernoulliSample p Ω Z.val), tangentProj_idem S _⟩
  map_add' X Y := Subtype.ext <| (congrArg (tangentProj S) (Matrix.ext fun i j => by
    by_cases h : (i,j) ∈ Ω <;> simp [bernoulliSample, sampleProj, h, mul_add])).trans ((tangentProjectionHom S).map_add _ _)
  map_smul' c X := Subtype.ext <| (congrArg (tangentProj S) (Matrix.ext fun i j => by
    by_cases h : (i,j) ∈ Ω <;> simp [bernoulliSample, sampleProj, h, mul_left_comm])).trans ((tangentProjectionHom S).map_smul c _)

end SampleReuse

/-- Information-limit recovery. The constants are uniform in the dimensions, rank,
incoherence parameter, sampling rate and positive singular values. -/
def InformationLimit : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n₁ n₂ r : ℕ) (M : Mat n₁ n₂) (S : CompactSVD M r) (μ p : ℝ),
        0 < n₁ → 0 < n₂ → 0 < r →
        1 ≤ μ → 0 ≤ p → p ≤ 1 → Incoherent S μ →
        C * μ * (r : ℝ) * Real.log ((n₁ : ℝ) + n₂) / (↑(min n₁ n₂) : ℝ) ≤ p →
        1 - Real.rpow ((n₁ : ℝ) + n₂) (-c) ≤ successProbability p M

end
end MatrixCompletion
