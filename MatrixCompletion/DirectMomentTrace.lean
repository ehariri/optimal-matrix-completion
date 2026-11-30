import MatrixCompletion.CycleFrame
import MatrixCompletion.EvenWord
import MatrixCompletion.EvenExpansion
import MatrixCompletion.EvenCount

/-! The coefficient of a trace partition is bounded by closing one cycle in the
rank space and counting repeated visits to its coordinate classes. -/
namespace MatrixCompletion.Online.Register.DirectMoment.DirectEven
open Matrix SampleReuse AxisRegister VisibleSampling.HiddenAxis
open scoped BigOperators Classical
noncomputable section

open private pathProduct from MatrixCompletion.EvenExpansion

private abbrev width (m n : ℕ) {A B : Type*} : A ⊕ B → ℕ := Sum.elim (fun _ => m) (fun _ => n)

private def sideFrame {A B : Type*} {m n r : ℕ} (U : Mat m r) (V : Mat n r) :
    (x : A ⊕ B) → Mat (width m n x) r
  | .inl _ => U
  | .inr _ => V

private theorem frame_sum {A B : Type*} [Fintype A] [Fintype B] {m n r : ℕ} (U : Mat m r) (V : Mat n r)
    (w : List (A ⊕ B)) :
    (∑ a : A → Fin m, ∑ b : B → Fin n,
      (gramProduct (Sum.elim (U ∘ a) (V ∘ b)) w).trace) =
      ∑ y : (x : A ⊕ B) → Fin (width m n x), (gramProduct (fun x => sideFrame U V x (y x)) w).trace := by
  let e := Equiv.sumPiEquivProdPi (fun x : A ⊕ B => Fin (width m n x))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have same : (fun x => sideFrame U V x (e.symm (a,b) x)) = Sum.elim (U ∘ a) (V ∘ b) := by
    funext x; cases x <;> rfl
  rw [same]

private theorem rank_le {m n r : ℕ} {M : Mat m n} (S : CompactSVD M r) {L : ℝ}
    (col : ∀ j, frameLeverage S.V j ≤ L) : (r : ℝ) ≤ n * L := by
  have unit (i : Fin r) : ∑ j, S.V j i ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun S.orthV i) i
  calc
    (r : ℝ) = ∑ i : Fin r, ∑ j, S.V j i ^ 2 := by simp [unit]
    _ = ∑ j, frameLeverage S.V j := Finset.sum_comm
    _ ≤ ∑ _ : Fin n, L := Finset.sum_le_sum fun j _ => col j
    _ = _ := by simp

private theorem sum_modes {k q : ℕ} {H : ((Fin k × Fin 2) → Fin q → Fin 3) → ℝ} {B : ℝ}
    (bound : ∀ s, |H s| ≤ B) :
    |∑ s, (∏ g, modeSign (s g))*H s| ≤ ((3:ℝ)^q)^(2*k)*B := by
  calc
    _ ≤ ∑ s, |(∏ g, modeSign (s g))*H s| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : (Fin k × Fin 2) → Fin q → Fin 3, B := Finset.sum_le_sum fun s _ => by
      simpa only [abs_mul,Finset.abs_prod,modeSign_abs,Finset.prod_const_one,one_mul] using bound s
    _ = _ := by simp [Nat.mul_comm]

/-- A fixed mode uses a single rank-space trace, even when successive factors
share only one physical coordinate. The column leverage pays for its rank. -/
private theorem mode_bound {X : Type*} [Fintype X] {m n r q k : ℕ} {M : Mat m n}
    (S : CompactSVD M r) {L : ℝ} (lp : 0≤L) (small : L≤1)
    (row : ∀ i,frameLeverage S.U i≤L) (col : ∀ j,frameLeverage S.V j≤L) (hk : 0<k)
    (z : Fin k × Fin 2 → Fin (q+1) → X) (cover : ∀ x,∃ g i,z g i=x) (s : Fin k × Fin 2 → Fin q → Fin 3) :
    |∑ a,∑ b,modeValue S z s a b| ≤ n*L^((2*k)*(q+1)-Fintype.card X) := by
  let ur (g : Fin k × Fin 2) := rTag z s (z g 0)
  let vr (g : Fin k × Fin 2) := cTag z s (z g 0)
  let us (g : Fin k × Fin 2) := (targets (z g) (rowMode (s g))).map (rTag z s)
  let vs (g : Fin k × Fin 2) := (targets (z g) (colMode (s g))).map (cTag z s)
  let w := cycleWord ur vr us vs
  have covered := cycleWord_cover ur vr us vs (rRoot z s) (cRoot z s) (rCovered z s cover) (cCovered z s cover)
  have point (a : RClass z s → Fin m) (b : CClass z s → Fin n) :
      modeValue S z s a b = (gramProduct (Sum.elim (S.U ∘ a) (S.V ∘ b)) w).trace := by
    rw [←cycleWord_trace _ _ ur vr us vs hk (rRoot z s) (cRoot z s)]
    simp only [modeValue,pathProduct,Function.comp_apply,modeScalar,frameRow,gramProduct,ur,vr,us,vs,List.map_map,Function.comp_def]
  let U := sideFrame (A:=RClass z s) (B:=CClass z s) S.U S.V
  have frame := cycleFrame_trace_bound _ U
    (fun x => by cases x <;> first | exact S.orthU | exact S.orthV) lp
    (fun x => by cases x <;> first | exact row | exact col) w covered
  have count := even_mode_exponent (rTag z s) (cTag z s) (rTag_onto z s) (cTag_onto z s)
    z cover s (rRoot z s) (cRoot z s) (rTag_inactive z s) (cTag_inactive z s)
  simp_rw [point]
  rw [frame_sum]
  refine frame.trans ((mul_le_mul_of_nonneg_right (rank_le S col) (pow_nonneg lp _)).trans ?_)
  rw [mul_assoc,←pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lp small
    (by simpa only [w,cycleWord_length,us,vs,List.length_map,Fintype.card_sum] using count)) (Nat.cast_nonneg n)

/-- Sum the expanded words for any covered labeling of a nonempty even trace. -/
theorem cycle_sum_bound {X : Type*} [Fintype X] {m n r q k : ℕ} {M : Mat m n}
    (S : CompactSVD M r) {L : ℝ} (lp : 0≤L) (small : L≤1)
    (row : ∀ i,frameLeverage S.U i≤L) (col : ∀ j,frameLeverage S.V j≤L) (hk : 0<k)
    (z : Fin k × Fin 2 → Fin (q+1) → X) (cover : ∀ x,∃ g i,z g i=x) :
    |∑ y : X → Entry m n, cycleTerm S (fun g => y ∘ z g)| ≤
      ((3:ℝ)^q)^(2*k) * (n * L^((2*k)*(q+1)-Fintype.card X)) := by
  rw [evenModeExpansion]
  exact sum_modes (mode_bound S lp small row col hk z cover)

end
end MatrixCompletion.Online.Register.DirectMoment.DirectEven

namespace MatrixCompletion.Online.Register.DirectMoment
open DirectEven
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 800000 in
/-- The direct bound for every alternating trace of physical coefficients, at the radius
and with the column-dimension factor required by the recovery theorem. -/
theorem raw_contraction {m n r : ℕ} {M : Mat m n} (S : CompactSVD M r) {L : ℝ}
    (lp : 0≤L) (small : L≤1) (row : ∀ i,frameLeverage S.U i≤L) (col : ∀ j,frameLeverage S.V j≤L)
    (q k : ℕ) : ContractionTest k (q+1) (rawCoeff S q) id L (n*((3:ℝ)^q)^(2*k)) := by
  intro P _
  rw [partition_cost]
  cases k with
  | zero =>
    rw [regroup]
    letI : IsEmpty P.parts := ⟨fun a => by
      obtain ⟨i, _⟩ := P.nonempty_of_mem_parts a.property
      have hi := i.isLt; simp at hi⟩
    simp
  | succ k =>
    rw [evenFactor_roots S (by omega)]
    have bound := cycle_sum_bound S lp small row col (Nat.zero_lt_succ k) (tag P) (tag_cover P)
    convert bound using 1
    · congr 1; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · rw [Fintype.card_coe,show 2*k.succ*(q+1)-P.parts.card = k.succ*(2*(q+1))-P.parts.card by rw [Nat.mul_comm 2 k.succ, Nat.mul_assoc]]
      simp only [Nat.succ_eq_add_one]; ac_rfl

end
end MatrixCompletion.Online.Register.DirectMoment
