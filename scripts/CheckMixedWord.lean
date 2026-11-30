import MatrixCompletion
import Lean.Util.FoldConsts

/-! Two copies of XABCADBECDEAY share X and Y. The five interior labels in each
copy are local to that factor. Test their complete rectangular trace at its exact leverage rate. -/
namespace MatrixCompletion.MixedWordCheck
open Online Online.Register Online.Register.DirectMoment.DirectEven
open scoped Classical
noncomputable section

private def word : Fin 13 → Fin 2 ⊕ Fin 5 :=
  ![.inl 0, .inr 0, .inr 1, .inr 2, .inr 0, .inr 3, .inr 1,
    .inr 4, .inr 2, .inr 3, .inr 4, .inr 0, .inl 1]

private def doubled (g : Fin 1 × Fin 2) (i : Fin 13) : Fin 2 ⊕ (Fin 2 × Fin 5) :=
  (word i).map id (fun x => (g.2,x))

/-- The 26 positions visit twelve labels and pay fourteen powers of leverage. -/
theorem twoEndpoints {m n r : ℕ} {M : Mat m n} (S : CompactSVD M r)
    {L : ℝ} (lp : 0 ≤ L) (small : L ≤ 1)
    (row : ∀ i, frameLeverage S.U i ≤ L) (col : ∀ j, frameLeverage S.V j ≤ L) :
    |∑ y, cycleTerm (q:=12) S (fun g => y ∘ doubled g)| ≤
      ((3:ℝ)^12)^2 * (n * L^14) := by
  have cover : ∀ x,∃ g i,doubled g i=x := by decide
  have count : 2 * 1 * (12+1) - Fintype.card (Fin 2 ⊕ (Fin 2 × Fin 5)) = 14 := by decide
  have bound := cycle_sum_bound S lp small row col (by decide : 0<1) doubled cover
  rw [count, Nat.mul_one] at bound
  convert bound using 1
  congr 1; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- Five visits to two frame labels cost three factors of leverage. One label
has two physical coordinates and the other has seven. -/
private def width (j : Bool) := if j then 2 else 7

example (U : (j : Bool) → Mat (width j) 7)
    (bessel : ∀ j, EnergyBound (U j) 1) {L : ℝ} (lp : 0 ≤ L)
    (row : ∀ j i, frameLeverage (U j) i ≤ L) :
    let w := [true, false, true, false, true]
    |∑ y : (j : Bool) → Fin (width j), ((w.map fun j =>
      Matrix.vecMulVec (U j (y j)) (U j (y j))).prod).trace| ≤ 7 * L^3 := by
  let w := [true, false, true, false, true]
  simpa only [w, List.length_cons, List.length_nil, Fintype.card_bool, Nat.reduceSub,
    Nat.cast_ofNat] using cycleFrame_bessel_trace_bound width U bessel lp row w (by decide)

/-- At zero leverage and moment order zero the empty product has full ambient trace. -/
example :
    |(1 : Mat 7 7).trace| ≤ 7 := by
  let U : (j : Fin 0) → Mat 0 7 := Fin.elim0
  have cap := cycleFrame_bessel_trace_bound (fun _ : Fin 0 => 0) U (fun i => i.elim0)
    (L:=0) le_rfl (fun i => i.elim0) [] (fun i => i.elim0)
  convert cap using 1 <;> simp

/-- The centered-sampling endpoint uses the ambient dimension even for a nonsquare matrix. -/
example {r : ℕ} {M : Mat 2 7} (S : CompactSVD M r) {μ : ℝ} (hμ : 0 ≤ μ)
    (inc : Incoherent S μ) :
    ContractionTest 2 1 (fun v : Fin 1 → Entry 2 7 => LocalIsometryProof.entryOuter S (v 0)) id
      (μ*r/2 + μ*r/7) 14 := by
  simpa using DirectMoment.endpoint_cycle_contraction S hμ inc 2

end
end MatrixCompletion.MixedWordCheck

open Lean in
private partial def projectDependencies (env : Environment) (todo : List Name) (seen : NameSet := {}) :
    NameSet := Id.run do
  let n :: ns := todo | return seen
  if seen.contains n then return projectDependencies env ns seen
  let some i := env.getModuleIdxFor? n | return projectDependencies env ns seen
  if env.header.moduleNames[i.toNat]!.getRoot != `MatrixCompletion then
    return projectDependencies env ns seen
  let some d := env.find? n | return projectDependencies env ns seen
  return projectDependencies env (d.getUsedConstantsAsSet.toList ++ ns) (seen.insert n)

open Lean in
run_cmd do
  let env ← getEnv
  let endpoint := projectDependencies env [`MatrixCompletion.Online.Register.endpoint_moment_tail]
  let rawPath := projectDependencies env [`MatrixCompletion.Online.Register.DirectMoment.raw_contraction]
  for route in [endpoint, rawPath] do
    for required in [`MatrixCompletion.Online.Register.DirectMoment.DirectEven.fixedVisit_energy,
        `MatrixCompletion.Online.Register.DirectMoment.DirectEven.cycleFrame_bessel_trace_bound] do
      unless route.contains required do throwError "missing shared trace dependency {required}"
  let path := projectDependencies env [`MatrixCompletion.matrix_completion_information_limit]
  for required in [`MatrixCompletion.Online.Register.DirectMoment.fullPower_tail_at_rate,
      `MatrixCompletion.Online.Register.DirectMoment.raw_contraction,
      `MatrixCompletion.Online.Register.DirectMoment.endpoint_cycle_contraction,
      `MatrixCompletion.Online.Register.endpoint_moment_tail] do
    unless path.contains required do throwError "missing recovery dependency {required}"
  for retired in [`MatrixCompletion.Online.Register.DirectMoment.variable_pair_contraction,
      `MatrixCompletion.Online.Register.DirectMoment.endpoint_contraction,
      `MatrixCompletion.Online.Register.TernaryBound] do
    if path.contains retired then throwError "found retired endpoint dependency {retired}"
  let raw := projectDependencies env [`MatrixCompletion.Online.Register.DirectMoment.raw_contraction]
  for required in [`evenFactor_roots, `cycle_sum_bound, `evenModeExpansion, `cycleWord_trace,
      `cycleFrame_trace_bound, `even_mode_exponent] do
    unless raw.contains (`MatrixCompletion.Online.Register.DirectMoment.DirectEven ++ required) do
      throwError "missing direct contraction dependency {required}"
  for retired in [`MatrixCompletion.Online.Register.DirectMoment.variable_pair_contraction,
      `MatrixCompletion.Online.VisibleSampling.HiddenExclusion.physical_ternary,
      `MatrixCompletion.Online.VisibleSampling.HiddenAxis.mode_energy] do
    if raw.contains retired then throwError "found retired coefficient dependency {retired}"
