import MatrixCompletion.EvenWord
import MatrixCompletion.DirectMomentWord
import MatrixCompletion.DirectMomentRegroup

/-! The trace of rectangular matrix units imposes alternating equalities
on consecutive root entries, with the final column joined to the first. -/
namespace MatrixCompletion.Online.Register.DirectMoment.DirectEven
open Matrix
open scoped BigOperators Classical
noncomputable section
variable {k m n q r : ℕ} {M : Mat m n}
local notation "E" => Entry m n
local notation "G" => Fin k × Fin 2

def pathValue (S : CompactSVD M r) (w : Fin (q+1) → E) :=
  directPathCoeff S q (w 0) (Fin.tail w)

def rootCycle (w : G → E) : Prop :=
  (∀ i, (w (i,0)).1=(w (i,1)).1) ∧ (∀ i, (w (i,1)).2=(w (finRotate k i,0)).2)

def cycleTerm (S : CompactSVD M r) (w : G → Fin (q+1) → E) : ℝ :=
  if rootCycle (fun g => w g 0) then ∏ g,pathValue S (w g) else 0

theorem evenFactor_roots (S : CompactSVD M r) (hk : 0<k)
    (P : Finpartition (Finset.univ : Finset (Fin (k*(2*(q+1)))))) :
    partitionContraction (traceWord (k:=k) (rawCoeff S q)) (traceSite id) P.parts =
      ∑ y : P.parts → E, cycleTerm S (fun g => y ∘ tag P g) := by
  rw [regroup]
  apply Finset.sum_congr rfl; intro y _
  -- Basis-vector inner products impose exactly the alternating root equalities.
  have unit (w : Fin (q+1) → E) : rawCoeff S q w =
      vecMulVec (Pi.single (w 0).1 (pathValue S w)) (Pi.single (w 0).2 1) := by
    ext a b
    simp [rawCoeff,vecMulVec_apply,Pi.single_apply,Prod.ext_iff,pathValue,ite_and,eq_comm]; split_ifs <;> rfl
  simp_rw [unit,transpose_vecMulVec]
  rw [alternating_outers hk]
  simp only [single_dotProduct,Pi.single_apply,mul_ite,mul_zero,mul_one,
    Finset.prod_mul_distrib,Fintype.prod_ite_zero,cycleTerm,rootCycle,Function.comp_apply,
    Fintype.prod_prod_type,Fin.prod_univ_two]
  rw [← ite_and]; exact if_congr and_comm rfl rfl

end
end MatrixCompletion.Online.Register.DirectMoment.DirectEven
