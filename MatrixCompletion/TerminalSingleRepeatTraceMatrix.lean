import MatrixCompletion.TerminalSingleRepeatTraceTransfer

/-! # Rectangular chaos moments from the deterministic partition contractions -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ m n d k : ℕ} {γ : Type*} [Fintype γ]
local notation "E" => Entry n₁ n₂
local notation "Samp" => Sample n₁ n₂

def matrixChaos (p : ℝ) (A : γ → Mat m n) (sites : γ → Fin d → E) (Ω : Samp) :=
  ∑ g, (∏ t, prefixDraw p Ω (sites g t)) • A g

def traceWord (A : γ → Mat m n) (u : Fin k → γ × γ) :=
  (List.ofFn (fun j => (A (u j).1).transpose * A (u j).2)).prod.trace

def wordPositions (k d : ℕ) : Fin k × (Fin 2 × Fin d) ≃ Fin (k*(2*d)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def traceSite (sites : γ → Fin d → E) (u : Fin k → γ × γ) (t : Fin (k*(2*d))) :=
  let x := (wordPositions k d).symm t
  sites (if x.2.1=0 then (u x.1).1 else (u x.1).2) x.2.2

theorem chaos_trace_moment (p L b K : ℝ) (hp : 0<p) (hp₁ : p≤1) (ln : 0≤L) (bp : 0<b) (b1 : b≤1)
    (kn : 0≤K) (k : ℕ) (width : 8*(k*(2*d):ℕ)*(L/p)≤b^2) (A : γ → Mat m n) (sites : γ → Fin d → E)
    (test : ∀ P : Finpartition (Finset.univ : Finset (Fin (k*(2*d)))), (∀ B ∈ P.parts, 2 ≤ B.card) →
      |partitionContraction (traceWord A) (traceSite sites) P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)) :
    (∑ Ω:Samp, bernoulliWeight p Ω * (((matrixChaos p A sites Ω).transpose*(matrixChaos p A sites Ω))^k).trace) ≤
      K * b^(k*(2*d)) := by
  have expand (Ω : Samp) : (((matrixChaos p A sites Ω).transpose*(matrixChaos p A sites Ω))^k).trace =
      ∑ u : Fin k → γ × γ, traceWord A u * ∏ t : Fin (k*(2*d)), prefixDraw p Ω (traceSite sites u t) := by
    let z g := ∏ t, prefixDraw p Ω (sites g t)
    have gram : (matrixChaos p A sites Ω).transpose*(matrixChaos p A sites Ω) =
        ∑ h : γ × γ, (z h.1 * z h.2) • ((A h.1).transpose * A h.2) := by
      simp only [matrixChaos, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul, Fintype.sum_prod_type, z]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    have pow := (MultilinearMap.mkPiAlgebraFin ℝ k (Mat n n)).map_sum
      (fun (_ : Fin k) (h : γ × γ) => (z h.1 * z h.2) • ((A h.1).transpose * A h.2))
    simp only [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate] at pow
    rw [gram, pow, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, mul_comm]; congr 1
    rw [← (wordPositions k d).prod_comp (fun t => prefixDraw p Ω (traceSite sites u t)), Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by
      simp only [Fintype.prod_prod_type, traceSite, Equiv.symm_apply_apply, Fin.prod_univ_two, z,
        if_true, if_neg (by decide : (1:Fin 2) ≠ 0)]
  simp_rw [expand]
  simpa using (le_abs_self _).trans
    (trace_moment_of_contractions p L b K hp hp₁ ln bp b1 kn Finset.univ (by simpa using width) (traceWord A) (traceSite sites) test)

end
end MatrixCompletion.Online.Register
