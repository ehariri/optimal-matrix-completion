import MatrixCompletion.Foundations

/-! # A sparse real equal-leverage frame, including dimensions not divisible by rank -/
namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical
open scoped BigOperators

def spike {r : ℕ} (k j : Fin r) : ℝ := if k = j then 1 else 0

structure LocalFrame (n r : ℕ) (lev width : ℝ) where
  U : Mat n r
  gram : U.transpose * U = 1
  leverage : ∀ i, ∑ j, (U i j)^2 ≤ lev
  width_le : ∀ k, ((univ.filter (fun i => U i k ≠ 0)).card : ℝ) ≤ width
  active : Finset (Fin n)
  many : n ≤ 2 * active.card
  pureRow : ∀ i ∈ active, ∃ k c, c ≠ 0 ∧ ∀ j, U i j = c * spike k j

private abbrev Rows {r : ℕ} (c : Fin r → ℕ) :=
  (Σ k, Fin (c k)) ⊕ (Fin r × Bool)

private def trow {r : ℕ} (c : Fin r → ℕ) (next : Equiv.Perm (Fin r))
    (a : ℝ) (t : Fin r → ℝ) : Rows c → Fin r → ℝ
  | .inl x, j => √a * spike x.1 j
  | .inr (k,b), j =>
      √(t (next k)/2) * spike k j +
        (if b then 1 else -1) * √(a-t (next k)/2) * spike (next k) j

private theorem tetris {n r : ℕ} (room : 4*r ≤ n)
    (c : Fin r → ℕ) (next : Equiv.Perm (Fin r)) (a : ℝ) (ha : 0 < a)
    (t : Fin r → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k ≤ a)
    (fixed : ∀ k, next k = k → t (next k) = 0)
    (balance : ∀ k, (c k : ℝ)*a + t (next k) + (2*a-t k) = 1)
    (size : (∑ k, c k) + 2*r = n) :
    Nonempty (LocalFrame n r a (1/a+4)) := by
  classical
  let e : Rows c ≃ Fin n := Fintype.equivFinOfCardEq (by
    simpa [Rows, Fintype.card_sigma, Nat.mul_comm] using size)
  let R := trow c next a t
  let U : Mat n r := fun i => R (e.symm i)
  let active := univ.image (fun x : Σ k, Fin (c k) => e (.inl x))
  have ac : active.card = ∑ k, c k := by
    have inj : Function.Injective (fun x : Σ k, Fin (c k) => e (.inl x)) :=
      e.injective.comp Sum.inl_injective
    simp [active,card_image_of_injective _ inj,Fintype.card_sigma]
  have sqA := Real.sq_sqrt ha.le
  have sqB (k) := Real.sq_sqrt (show 0 ≤ t (next k)/2 by linarith [(ht (next k)).1])
  have sqC (k) := Real.sq_sqrt (show 0 ≤ a-t (next k)/2 by linarith [(ht (next k)).2])
  refine ⟨⟨U, ?_, ?_, ?_, active, by omega, ?_⟩⟩
  · ext j l
    change (∑ i, R (e.symm i) j * R (e.symm i) l) = _
    rw [e.symm.sum_comp (fun x => R x j * R x l), Fintype.sum_sum_type,Fintype.sum_sigma,
      Fintype.sum_prod_type]
    have pure (k : Fin r) : (∑ x : Fin (c k), R (.inl ⟨k,x⟩) j * R (.inl ⟨k,x⟩) l) =
        (c k : ℝ)*a * (spike k j * spike k l) := by
      simp [R,trow]; linear_combination (c k : ℝ) * spike k j * spike k l * sqA
    have mixed (k : Fin r) :
        (∑ b : Bool, R (.inr (k,b)) j * R (.inr (k,b)) l) =
          t (next k) * (spike k j * spike k l) +
          (2*a-t (next k)) * (spike (next k) j * spike (next k) l) := by
      simp only [R,trow,Fintype.sum_bool,Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul]
      linear_combination (2 * spike k j * spike k l) * sqB k +
        (2 * spike (next k) j * spike (next k) l) * sqC k
    simp_rw [pure,mixed]
    rw [sum_add_distrib, Equiv.sum_comp next (fun k => (2*a-t k)*(spike k j * spike k l))]
    rw [← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
    simp_rw [← add_mul,balance,one_mul]
    by_cases h : j=l
    · simp [spike,Matrix.one_apply,h]
    · simp [spike,h,Ne.symm h]
  · intro i
    change (∑ j, (R (e.symm i) j)^2) ≤ a
    cases e.symm i with
    | inl x =>
      simp [R,trow,spike,ite_pow,sqA]
    | inr x =>
      obtain ⟨k,b⟩ := x
      have cross (j : Fin r) : √(t (next k)/2) * (spike k j * spike (next k) j) = 0 := by
        by_cases h : next k = k
        · simp [fixed k h]
        · by_cases hk : k = j
          · subst j; simp [spike,h]
          · simp [spike,hk]
      have term (j) : (R (.inr (k,b)) j)^2 =
          (t (next k)/2)*(spike k j)^2 + (a-t (next k)/2)*(spike (next k) j)^2 := by
        cases b <;> simp only [R,trow,Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul] <;>
          first | linear_combination (spike k j)^2 * sqB k + (spike (next k) j)^2 * sqC k +
                    (2*√(a-t (next k)/2)) * cross j
                | linear_combination (spike k j)^2 * sqB k + (spike (next k) j)^2 * sqC k -
                    (2*√(a-t (next k)/2)) * cross j
      simp_rw [term]; rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      simp [spike,ite_pow]
  · intro j
    rw [card_filter, e.symm.sum_comp (fun x => if R x j ≠ 0 then 1 else 0),
      Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type]
    have pure (k : Fin r) : (∑ x : Fin (c k), if R (.inl ⟨k,x⟩) j ≠ 0 then 1 else 0) ≤
        if k=j then c k else 0 := by by_cases h : k=j <;> simp [R,trow,spike,h,(Real.sqrt_pos.2 ha).ne']
    have mixed (k : Fin r) : (∑ b : Bool, if R (.inr (k,b)) j ≠ 0 then 1 else 0) ≤
        (if k=j then 2 else 0) + (if next k=j then 2 else 0) := by
      by_cases h : k=j <;> by_cases g : next k=j <;>
        simp [R,trow,spike,h,g] <;> split_ifs <;> omega
    have h := Nat.add_le_add (sum_le_sum (s := univ) (fun k _ => pure k)) (sum_le_sum (s := univ) (fun k _ => mixed k))
    rw [sum_add_distrib,Equiv.sum_comp next (fun k => if k=j then 2 else 0)] at h
    simp only [sum_ite_eq',mem_univ,if_true] at h
    have cg : (c j:ℝ) ≤ 1/a := (le_div_iff₀ ha).2 (by linarith [balance j,(ht (next j)).1,(ht j).2])
    push_cast
    exact (show (_ : ℝ) ≤ (c j:ℝ)+ (2+2) by exact_mod_cast h).trans (by linarith)
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact ⟨x.1,√a,(Real.sqrt_pos.2 ha).ne',fun _ => by simp [U,R,trow]⟩

/-- The integer quotients locate the two-row transitions. The remainders specify
the exact column energy to assign at each transition. -/
theorem equal_frame {n r : ℕ} (hr : 0 < r) (room : 4*r ≤ n) :
    Nonempty (LocalFrame n r ((r:ℝ)/n) (1/((r:ℝ)/n)+4)) := by
  cases r with
  | zero => omega
  | succ d =>
    let r := d+1
    have rp : 0 < r := Nat.succ_pos d
    have np : 0 < n := by omega
    have nr : (0:ℝ) < n := by exact_mod_cast np
    let q (k : ℕ) := k*n/r
    let remn (k : ℕ) := k*n%r
    let count (k : ℕ) := q (k+1)-q k-2
    let next : Equiv.Perm (Fin (d+1)) := Equiv.addRight 1
    have space (k : ℕ) : q k + 4 ≤ q (k+1) := by
      unfold q
      rw [← Nat.add_mul_div_left (k*n) 4 rp]
      apply Nat.div_le_div_right
      dsimp [r]; nlinarith only [room]
    have count_eq (k : ℕ) : count k + q k + 2 = q (k+1) := by
      dsimp [count]; have := space k; omega
    have splitn (k : ℕ) : remn k + r*q k = k*n := Nat.mod_add_div _ _
    have next_rem (k : Fin (d+1)) : remn (next k).val = remn (k.val+1) := by
      change remn (k+1 : Fin (d+1)).val = _
      rw [Fin.val_add_one]
      split_ifs with h
      · subst k; simp [remn,r,Fin.last]
      · rfl
    refine tetris room (fun k => count k.val) next ((r:ℝ)/n) (by positivity)
      (fun k => (remn k.val:ℝ)/n) ?_ ?_ ?_ ?_
    · intro k
      exact ⟨by positivity, div_le_div_of_nonneg_right
        (by exact_mod_cast (Nat.mod_lt (k.val*n) rp).le) nr.le⟩
    · intro k hk
      rw [hk]; have hk' := congrArg Fin.val hk
      change (k+1 : Fin (d+1)).val = k.val at hk'
      rw [Fin.val_add_one] at hk'
      split_ifs at hk' <;> try omega
      simp [← hk',remn]
    · intro k
      simp only
      rw [next_rem k]
      have h1 : (remn k.val:ℝ) + r*(q k.val:ℝ) = (k.val:ℝ)*n := by exact_mod_cast splitn k.val
      have h2 : (remn (k.val+1):ℝ) + r*(q (k.val+1):ℝ) = ((k.val:ℝ)+1)*n := by
        exact_mod_cast splitn (k.val+1)
      have hc : (count k.val:ℝ) + q k.val + 2 = q (k.val+1) := by exact_mod_cast count_eq k.val
      field_simp
      nlinarith only [h1,h2,congrArg (fun z : ℝ => (r:ℝ)*z) hc]
    · have telesc (l : ℕ) : (∑ k ∈ range l, count k)+2*l = q l := by
        induction l with
        | zero => simp [q]
        | succ l h => rw [sum_range_succ]; have := count_eq l; omega
      rw [Fin.sum_univ_eq_sum_range]
      simpa [q,r,rp.ne'] using telesc r

end
end MatrixCompletion.Minimax
