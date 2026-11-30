import MatrixCompletion.TerminalSingleRepeatTracePartitions

/-! # Counting the cumulant contractions at a bounded trace order -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*}

/-- Budget for all choices of partners for one distinguished position. -/
theorem block_step_cost {p L b : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (ln : 0 ≤ L) (bp : 0 < b) (b1 : b ≤ 1)
    (U : Finset ι) (width : 8 * (U.card : ℝ) * (L / p) ≤ b ^ 2) :
    ∑ B ∈ U.powerset, |drawCumulant p B.card| * L^B.card * b^(U.card-B.card) ≤ b^(U.card+1) := by
    let n := U.card
    let f (j : ℕ) := (if j=0 then 0 else (j.factorial:ℝ)*(2*(L/p))^j)*b^(n-j)
    calc _ ≤ ∑ B ∈ U.powerset, f B.card := Finset.sum_le_sum fun B _ => by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg bp.le _)
          split_ifs with hz
          · simp [hz, drawCumulant_one hp]
          · exact (mul_le_mul_of_nonneg_right (drawCumulant_abs hp hp₁ B.card) (pow_nonneg ln _)).trans_eq
              (by rw [mul_assoc, ← mul_pow]; congr 2; ring)
      _ = ∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*((j+1).factorial*(2*(L/p))^(j+1)*b^(n-(j+1))) := by
          rw [Finset.sum_powerset_apply_card f, Finset.sum_range_succ']; simp [f]; rfl
      _ ≤ ∑ j ∈ Finset.range n, b^(n+1)*(1/2:ℝ)^(j+1) := Finset.sum_le_sum fun j hj => by
          have hj' : j+1 ≤ n := Finset.mem_range.mp hj
          have comb : (n.choose (j+1):ℝ)*(j+1).factorial ≤ (n:ℝ)^(j+1) := by
            have := Nat.descFactorial_le_pow n (j+1)
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at this; exact_mod_cast this
          have step : (2*(n:ℝ)*(L/p))^(j+1) ≤ (b^2*(1/2))^(j+1) :=
            pow_le_pow_left₀ (by positivity) (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (div_nonneg ln hp.le)]) _
          have powle : b^(2*(j+1)+(n-(j+1))) ≤ b^(n+1) := pow_le_pow_of_le_one bp.le b1 (by omega)
          calc _ = ((n.choose (j+1):ℝ)*(j+1).factorial)*(2*(L/p))^(j+1)*b^(n-(j+1)) := by ring
            _ ≤ (n:ℝ)^(j+1)*(2*(L/p))^(j+1)*b^(n-(j+1)) := by gcongr
            _ = (2*(n:ℝ)*(L/p))^(j+1)*b^(n-(j+1)) := by rw [← mul_pow]; congr 2; ring
            _ ≤ (b^2*(1/2))^(j+1)*b^(n-(j+1)) := by gcongr
            _ = b^(2*(j+1)+(n-(j+1)))*(1/2:ℝ)^(j+1) := by rw [mul_pow, ← pow_mul, pow_add]; ring
            _ ≤ _ := by gcongr
      _ ≤ b^(n+1)*1 := by
          rw [← Finset.mul_sum]; gcongr; simp_rw [pow_succ']
          rw [← Finset.mul_sum]; linarith [sum_geometric_two_le n]
      _ = b^(n+1) := mul_one _

end
end MatrixCompletion.Online.Register
