import MatrixCompletion.ReferenceDrift
import MatrixCompletion.TerminalRegisterTensor

/-! Each label has a fixed register: `none` is the vacuum and `some a` records the physical index.
Reading a word gives a row, diagonal, or column of rank-one operators on that register.
This is the matrix-unit construction of Albar, Junge and Zhao, §2, specialized to frames. -/
namespace MatrixCompletion.Online.Register.DirectMoment.DirectEven
open Matrix
open private frame_pair from MatrixCompletion.Foundations
open scoped BigOperators Classical
noncomputable section

private def mark (active : Prop) [Decidable active] {α : Type*} (i : α) : Option α :=
  if active then some i else none

private def leg {n r : ℕ} (U : Mat n r) (active : Prop) [Decidable active] (a : Fin n)
    (x : Option (Fin n) × Fin r) : ℝ := if mark active a = x.1 then U a x.2 else 0

private theorem leg_apply {n r : ℕ} (U : Mat n r) (b : Prop) [Decidable b]
    (v : Option (Fin n) × Fin r → ℝ) (a : Fin n) :
    (∑ x,leg U b a x * v x) = ∑ k,U a k * v (mark b a,k) := by
  simp [leg,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq]

private theorem leg_energy {n r : ℕ} (U : Mat n r) (bessel : EnergyBound U 1)
    {L : ℝ} (lp : 0≤L) (lev : ∀ i,frameLeverage U i≤L) (b : Prop) [Decidable b] :
    EnergyBound (leg U b) (L^(if b then 1 else 0)) := by
  intro f
  simp_rw [leg_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : b
  · simp only [if_pos h,mark,pow_one]
    have cs (a : Fin n) := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U a) (fun k => f (some a,k))).trans
      (mul_le_mul_of_nonneg_right (lev a) (Finset.sum_nonneg fun k _ => sq_nonneg _))
    rw [Fintype.sum_option]
    exact (Finset.sum_le_sum fun a _ => cs a).trans (by
      rw [←Finset.mul_sum]; gcongr; apply le_add_of_nonneg_left; positivity)
  · simpa only [mark,if_neg h,pow_zero,one_mul] using
      (bessel (fun k => f (none,k))).trans (by
        simp only [one_mul,Fintype.sum_option]; apply le_add_of_nonneg_right; positivity)

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {w : Q → ℕ} {r : ℕ}
private abbrev Registers {Q : Type*} (w : Q → ℕ) := (j : Q) → Option (Fin (w j))
local notation "A" => Registers w
local notation "H" => (A → Fin r → ℝ)

private def energy (f : H) := ∑ z,∑ k,(f z k)^2

/-- Row, diagonal or column matrix units according to the two visits at the cut. -/
private def advance (j : Q) (U : Mat (w j) r) (old later : Prop) [Decidable old] [Decidable later]
    (f : H) (z : A) (k : Fin r) : ℝ :=
  ∑ a, (if mark later a = z j then U a k else 0) *
    (∑ l,U a l * f (Function.update z j (mark old a)) l)

/-- The two legs of a visit cost one leverage factor each in squared energy exactly when
the corresponding end of the register is occupied. All other registers are spectators. -/
theorem fixedVisit_energy (j : Q) (U : Mat (w j) r) (bessel : EnergyBound U 1)
    {L : ℝ} (lp : 0≤L) (lev : ∀ i,frameLeverage U i≤L)
    (old later : Prop) [Decidable old] [Decidable later] (f : H) :
    energy (advance j U old later f) ≤ L^((if old then 1 else 0)+(if later then 1 else 0))*energy f := by
  let e := Equiv.piSplitAt j (fun a => Option (Fin (w a)))
  unfold energy
  rw [←e.symm.sum_comp,←e.symm.sum_comp (fun z => ∑ k,(f z k)^2)]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_comm (f:=fun a b => ∑ k,(f (e.symm (a,b)) k)^2),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  let v (x : Option (Fin (w j)) × Fin r) := f (e.symm (x.1,b)) x.2
  let g (a : Fin (w j)) := ∑ l,U a l * v (mark old a,l)
  have h₁ := leg_energy U bessel lp lev old v
  simp_rw [leg_apply] at h₁
  have h₂ := (EnergyBound.transpose (pow_nonneg lp _) (leg_energy U bessel lp lev later)) g
  rw [Fintype.sum_prod_type] at h₁ h₂
  have tag (a : Option (Fin (w j))) : (e.symm (a,b)) j = a := by simp [e]
  have upd (a c : Option (Fin (w j))) : Function.update (e.symm (a,b)) j c = e.symm (c,b) := by
    funext k; by_cases h : k=j <;> simp [e,Equiv.piSplitAt,Function.update,h]
  simp only [advance,tag,upd]
  change _ ≤ L^_ * _
  rw [pow_add,mul_comm (L^_),mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (pow_nonneg lp _))

private abbrev Assign (w : Q → ℕ) (S : Finset Q) := (j : S) → Fin (w j)
local notation "V" => Assign w

private def coord {S : Finset Q} (y : V S) (j : Q) : Option (Fin (w j)) :=
  if hj : j∈S then some (y ⟨j,hj⟩) else none

private def boundary {S : Finset Q} (R : Finset Q) (y : V S) : A :=
  fun j => if j∈R then coord y j else none

private def drop {j : Q} {S : Finset Q} (y : V (insert j S)) : V S :=
  fun k => y ⟨k,Finset.mem_insert_of_mem k.property⟩

omit [Fintype Q] in
/-- Isolate the head coordinate, summing it when the suffix no longer fixes it. -/
private theorem sum_head (j : Q) (S : Finset Q) (G : V S → Fin (w j) → ℝ) :
    (∑ y : V (insert j S), G (drop y) (y ⟨j,Finset.mem_insert_self ..⟩)) =
    ∑ z : V S,∑ a, if mark (j∈S) a = coord z j then G z a else 0 := by
  by_cases h : j∈S
  · have eq := Finset.insert_eq_of_mem h
    simp only [mark,if_pos h,coord,dif_pos h,Option.some.injEq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    let bij : V (insert j S) ≃ V S := {
      toFun := drop
      invFun := fun z i => z ⟨i, by simpa only [eq] using i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact bij.sum_comp (fun z => G z (z ⟨j,h⟩))
  · simp only [mark,if_neg h,coord,dif_neg h,if_true]
    let curry (T : Finset Q) : V T ≃ (∀ i∈T,Fin (w i)) :=
      ⟨fun y i hi => y ⟨i,hi⟩,fun y i => y i i.property,fun _ => rfl,fun _ => rfl⟩
    let e := (curry (insert j S)).trans ((Finset.insertPiProdEquiv (fun i => Fin (w i)) h).trans
      ((Equiv.prodComm ..).trans ((curry S).symm.prodCongr (Equiv.refl _))))
    rw [←Fintype.sum_prod_type (fun z : V S × Fin (w j) => G z.1 z.2)]
    exact e.sum_comp (fun z => G z.1 z.2)

omit [Fintype Q] in
private theorem boundary_head {S R : Finset Q} (j : Q) (y : V (insert j S)) :
    Function.update (boundary (insert j R) (drop y)) j (mark (j∈R) (y ⟨j,Finset.mem_insert_self ..⟩)) =
      boundary R y := by
  funext k
  by_cases h : k=j
  · subst k; simp [boundary,mark,coord]
  · by_cases hs : k∈S <;> simp [boundary,coord,drop,h,hs]

private def labels : List Q → Finset Q
  | [] => ∅
  | j::xs => insert j (labels xs)

private def value (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ) :
    (xs : List Q) → V (labels xs) → Fin r → ℝ
  | [], _ => v
  | j::xs, y =>
    let a := y ⟨j,Finset.mem_insert_self ..⟩
    fun k => U j a k * (U j a ⬝ᵥ value U v xs (drop (j:=j) y))

/-- Pair the propagated vector with the remaining rank-one word, summing the suffix assignments. -/
private def amplitude (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ)
    (R : Finset Q) (xs : List Q) (f : H) :=
  ∑ y : V (labels xs), f (boundary R y) ⬝ᵥ value U v xs y

omit [Fintype Q] in
private theorem amplitude_cons (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ)
    (j : Q) (xs : List Q) (R : Finset Q) (f : H) :
    amplitude U v R (j::xs) f = amplitude U v (insert j R) xs (advance j (U j) (j∈R) (j∈(labels xs)) f) := by
  let S := (labels xs)
  let G (z : V S) (a : Fin (w j)) :=
    (U j a ⬝ᵥ f (Function.update (boundary (insert j R) z) j (mark (j∈R) a))) * (U j a ⬝ᵥ value U v xs z)
  trans ∑ y : V (insert j S), G (drop y) (y ⟨j,Finset.mem_insert_self ..⟩)
  · unfold amplitude
    apply Finset.sum_congr rfl; intro y _
    simp only [G,boundary_head,value,dotProduct,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [sum_head]
  unfold amplitude
  apply Finset.sum_congr rfl; intro y _
  have addr : boundary (insert j R) y j = coord y j := if_pos (Finset.mem_insert_self ..)
  unfold advance dotProduct
  simp only [Finset.sum_mul,addr,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [S]
  by_cases h : mark (j∈labels xs) a = coord y j
  · simp only [h,if_true,G,dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  · simp only [h,if_false,Finset.sum_const_zero]
private def cost (R : Finset Q) : List Q → ℕ
  | [] => 0
  | j::xs => ((if j∈R then 1 else 0)+(if j∈labels xs then 1 else 0)) + cost (insert j R) xs

omit [Fintype Q] in
private theorem cost_count (R : Finset Q) (xs : List Q) :
    cost R xs + ((labels xs) \ R).card + (labels xs).card = 2*xs.length := by
  induction xs generalizing R with
  | nil => simp [cost,labels]
  | cons j xs ih =>
    let S := labels xs
    have eq : insert j S \ R = if j∈R then S \ insert j R else insert j (S \ insert j R) := by
      ext a; by_cases h : a=j <;> split_ifs <;> simp_all [Finset.mem_sdiff]
    have prev := ih (insert j R)
    change _ + (S \ insert j R).card + S.card = _ at prev
    change ((if j∈R then 1 else 0)+(if j∈S then 1 else 0) + _) + (insert j S \ R).card + (insert j S).card = _
    rw [eq]
    by_cases hr : j∈R <;> by_cases hs : j∈S <;> simp [hr,hs] at * <;> omega

private def basis (i : Fin r) (k : Fin r) : ℝ := if k=i then 1 else 0

private theorem amplitude_sq (U : (j : Q) → Mat (w j) r)
    (bessel : ∀ j,EnergyBound (U j) 1) {L : ℝ} (lp : 0≤L)
    (lev : ∀ j a,frameLeverage (U j) a≤L) (i : Fin r) (xs : List Q) (R : Finset Q) (f : H) :
    (amplitude U (basis i) R xs f)^2 ≤ L^(cost R xs)*energy f := by
  induction xs generalizing f R with
  | nil =>
    have empty (y : V ∅) : boundary R y = fun _ => none := by funext k; simp [boundary,coord]
    simp only [amplitude,labels,cost,value,Fintype.sum_unique,empty,basis,dotProduct,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,pow_zero,one_mul]
    exact (Finset.single_le_sum (fun k _ => sq_nonneg (f (fun _ => none) k)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun k _ => sq_nonneg (f z k)) (Finset.mem_univ _))
  | cons j xs ih =>
    rw [amplitude_cons,cost,pow_add,mul_comm (L^_),mul_assoc]
    exact (ih _ _).trans (mul_le_mul_of_nonneg_left
      (fixedVisit_energy j (U j) (bessel j) lp (lev j) _ _ f) (pow_nonneg lp _))

omit [Fintype Q] in
private theorem value_prod (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ)
    (y : (j : Q) → Fin (w j)) (xs : List Q) :
    value U v xs (fun a => y a.val) = (xs.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod *ᵥ v := by
  induction xs with
  | nil => simp [value]
  | cons j xs ih =>
    simp only [value,List.map_cons,List.prod_cons,←Matrix.mulVec_mulVec,Matrix.vecMulVec_mulVec,←ih]
    rfl

/-- Each repeat costs one leverage factor. Labels can use Bessel frames of different widths. -/
theorem cycleFrame_bessel_trace_bound (width : Q → ℕ) (U : (j : Q) → Mat (width j) r)
    (bessel : ∀ j,EnergyBound (U j) 1) {L : ℝ} (lp : 0≤L)
    (lev : ∀ j i,frameLeverage (U j) i≤L) (w : List Q) (cover : ∀ j,j∈w) :
    |∑ y : (j : Q) → Fin (width j), ((w.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod).trace| ≤
      r * L^(w.length-Fintype.card Q) := by
  have ls (ys : List Q) : labels ys = ys.toFinset := by induction ys <;> simp_all [labels]
  have full : labels w = Finset.univ := by rw [ls]; exact Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (cover j)
  let e : ((j : Q) → Fin (width j)) ≃ Assign width (labels w) :=
    ⟨fun y j => y j.val,fun z j => z ⟨j,full ▸ Finset.mem_univ j⟩,fun _ => rfl,fun _ => rfl⟩
  have count := cost_count (∅ : Finset Q) w
  rw [full,Finset.sdiff_empty,Finset.card_univ] at count
  have ex : cost ∅ w = 2*(w.length-Fintype.card Q) := by omega
  let M (y : (j : Q) → Fin (width j)) := (w.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod
  have diag (i : Fin r) : |∑ y,M y i i| ≤ L^(w.length-Fintype.card Q) := by
    let f (z : Registers width) (k : Fin r) := if z=(fun _ => none) then basis i k else 0
    have bound := amplitude_sq U bessel lp lev i w ∅ f
    have amp : amplitude U (basis i) ∅ w f = ∑ y,M y i i := by
      unfold amplitude; rw [←e.sum_comp]
      apply Finset.sum_congr rfl; intro y _
      have addr : boundary ∅ (e y) = fun _ => none := by funext k; simp [boundary]
      rw [addr]
      simp only [f,if_true]; rw [show e y = fun j : (labels w : Finset Q) => y j.val from rfl,value_prod]
      simp [M,Matrix.mulVec,dotProduct,basis,ite_mul,mul_ite]
    rw [amp,ex,Nat.mul_comm 2,pow_mul,show energy f = 1 by simp [energy,f,basis,ite_pow,zero_pow],mul_one] at bound
    apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg lp _)).mp
    simpa using bound
  change |∑ y,(M y).trace| ≤ _
  simp only [Matrix.trace,Matrix.diag_apply]; rw [Finset.sum_comm]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => diag i).trans_eq (by simp))


/-- Orthonormal columns give the contractive frames used by the rectangular coefficient. -/
theorem cycleFrame_trace_bound (width : Q → ℕ) (U : (j : Q) → Mat (width j) r)
    (orth : ∀ j,(U j).transpose * U j = 1) {L : ℝ} (lp : 0≤L)
    (lev : ∀ j i,frameLeverage (U j) i≤L) (w : List Q) (cover : ∀ j,j∈w) :
    |∑ y : (j : Q) → Fin (width j), ((w.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod).trace| ≤
      r * L^(w.length-Fintype.card Q) := by
  apply cycleFrame_bessel_trace_bound width U _ lp lev w cover
  intro j x
  simpa only [one_mul,mulVec_mulVec,orth,one_mulVec,dotProduct,←sq] using
    (frame_pair (U j) x (U j *ᵥ x)).le

end
end MatrixCompletion.Online.Register.DirectMoment.DirectEven
