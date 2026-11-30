import MatrixCompletion.CycleFrame
import MatrixCompletion.DirectMomentRegroup
import MatrixCompletion.TerminalSingleRepeatTraceReveal

/-! The projected matrix units form a Bessel family in the ambient matrix space.
Each repeated visit to one of them therefore costs its leverage in the frame cycle. -/
namespace MatrixCompletion.Online.Register.DirectMoment
open Matrix LocalIsometryProof
open scoped BigOperators Classical
noncomputable section
variable {m n r : ℕ} {M : Mat m n}
local notation "N" => m*n

private def tangentFrame (S : CompactSVD M r) : Mat N N :=
  fun e => entryVector (projectedEntry S (finProdFinEquiv.symm e))

private theorem tangentFrame_bessel (S : CompactSVD M r) : EnergyBound (tangentFrame S) 1 := by
  intro x
  have ip (e : Entry m n) : ∑ j, entryVector (projectedEntry S e) j * x j =
      tangentProj S (entryMatrix x) e.1 e.2 := by
    conv_lhs => rw [← entryVector_entryMatrix x]
    exact (entryVector_dot _ _).trans (projectedEntry_pairing S e.1 e.2 _)
  change (∑ e : Fin N, (∑ j, entryVector (projectedEntry S (finProdFinEquiv.symm e)) j * x j)^2) ≤ _
  simp_rw [ip]
  change (∑ e, entryVector (tangentProj S (entryMatrix x)) e ^ 2) ≤ _
  rw [entryVector_energy, one_mul, show (∑ j, x j ^ 2) = frobeniusNorm (entryMatrix x)^2 by
    rw [←entryVector_energy, entryVector_entryMatrix]]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (tangentProj_contraction S _) 2

/-- A word in projected matrix units is already a cycle of symmetric rank-one factors.
The trace dimension is the full rectangular ambient dimension. -/
theorem endpoint_cycle_contraction (S : CompactSVD M r) {μ : ℝ} (hμ : 0≤μ)
    (inc : Incoherent S μ) (k : ℕ) :
    ContractionTest k 1 (fun v : Fin 1 → Entry m n => entryOuter S (v 0)) id
      (μ*r/m+μ*r/n) ((N : ℕ) : ℝ) := by
  let L := μ*r/m+μ*r/n
  have lp : 0 ≤ L := by dsimp [L]; positivity
  have leverage (i : Fin N) : frameLeverage (tangentFrame S) i ≤ L :=
    (entryVector_energy _).trans_le (projectedEntry_energy_le S inc _ _)
  intro P _
  let w := (List.finRange k).flatMap fun i => [tag P (i,0) 0, tag P (i,1) 0]
  have cover (b : P.parts) : b ∈ w := by
    obtain ⟨⟨i,s⟩,t,hs⟩ := tag_cover P b
    have ht : t=0 := Subsingleton.elim _ _
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩
    fin_cases s <;> simp_all
  have len : w.length = k*2 := by simp [w,List.length_flatMap]
  have frame := DirectEven.cycleFrame_bessel_trace_bound (fun _ : P.parts => N)
    (fun _ => tangentFrame S) (fun _ => tangentFrame_bessel S) lp (fun _ => leverage) w cover
  rw [regroup,partition_cost]
  let e := Equiv.piCongrRight (fun _ : P.parts => (finProdFinEquiv : Entry m n ≃ Fin N))
  rw [←e.symm.sum_comp]
  convert frame using 1
  · congr 1
    apply Finset.sum_congr rfl; intro y _
    simp [w,List.ofFn_eq_map,List.flatMap_def,List.prod_flatten,
      e,entryOuter,tangentFrame,List.map_map,Function.comp_def,Matrix.transpose_vecMulVec]
  · simp [len,L]

end
end MatrixCompletion.Online.Register.DirectMoment
