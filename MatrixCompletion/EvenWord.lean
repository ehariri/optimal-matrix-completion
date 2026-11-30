import MatrixCompletion.Foundations

/-! Each row-root pair and each column-root pair joins two factor ends.
Following them alternately gives one cyclic product in the common rank space. -/
namespace MatrixCompletion.Online.Register.DirectMoment.DirectEven
open Matrix
open scoped BigOperators
noncomputable section
variable {U V X : Type*} {r k : ℕ}
private abbrev G (k : ℕ) := Fin k × Fin 2

def gramProduct (f : X → Fin r → ℝ) (w : List X) : Mat r r :=
  (w.map (fun x => vecMulVec (f x) (f x))).prod

private def segment (root : X) (out back : List X) := root :: (out ++ back.reverse)

variable (ur : G k → U) (vr : G k → V) (us : G k → List U) (vs : G k → List V)
private def pairWord (i : Fin k) : List (U ⊕ V) :=
  segment (.inr (vr (i,0))) ((vs (i,0)).map .inr) ((us (i,0)).map .inl) ++
  segment (.inl (ur (i,1))) ((us (i,1)).map .inl) ((vs (i,1)).map .inr)

def cycleWord : List (U ⊕ V) := (List.ofFn (pairWord ur vr us vs)).flatten

theorem cycleWord_length :
    (cycleWord ur vr us vs).length = 2*k + ∑ g, ((us g).length + (vs g).length) := by
  simp only [cycleWord,List.length_flatten,List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    pairWord,segment,List.length_append,List.length_cons,List.length_reverse,List.length_map,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [add_assoc,add_comm,add_left_comm,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem cycleWord_cover (row : ∀ i,ur (i,0)=ur (i,1)) (col : ∀ i,vr (i,1)=vr (finRotate k i,0))
    (hu : ∀ x,∃ g,x=ur g ∨ x∈us g) (hv : ∀ x,∃ g,x=vr g ∨ x∈vs g) :
    ∀ x,x∈cycleWord ur vr us vs := by
  have atPair {x} (i : Fin k) (mem : x ∈ pairWord ur vr us vs i) : x ∈ cycleWord ur vr us vs :=
    List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩,mem⟩
  rintro (x|x)
  · obtain ⟨⟨i,j⟩,h⟩ := hu x
    apply atPair i
    fin_cases j <;> simp [pairWord,segment,row] at h ⊢ <;> tauto
  · obtain ⟨⟨i,j⟩,h⟩ := hv x
    fin_cases j
    · apply atPair i; simp [pairWord,segment] at h ⊢; tauto
    · rcases h with h | h
      · apply atPair (finRotate k i); simp [pairWord,segment,h,col]
      · apply atPair i; simp [pairWord,segment]; exact Or.inr (Or.inr h)

def modeScalar (f : U → Fin r → ℝ) (g : V → Fin r → ℝ)
    (ur : G k → U) (vr : G k → V) (us : G k → List U) (vs : G k → List V) (i : G k) :=
  ((f (ur i)) ᵥ* gramProduct f (us i)) ⬝ᵥ ((g (vr i)) ᵥ* gramProduct g (vs i))

private theorem gram_append (F : X → Fin r → ℝ) (a b : List X) :
    gramProduct F (a++b) = gramProduct F a * gramProduct F b := by simp [gramProduct]

private theorem gram_reverse (F : X → Fin r → ℝ) (w : List X) :
    gramProduct F w.reverse = (gramProduct F w).transpose := by
  induction w with
  | nil => simp [gramProduct]
  | cons x xs ih =>
    rw [List.reverse_cons,gram_append,ih]
    simp only [gramProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,transpose_mul]
    congr 1; ext i j; exact mul_comm ..

private theorem gram_segment (F : X → Fin r → ℝ) (x : X) (a b : List X) :
    gramProduct F (segment x a b) =
      vecMulVec (F x) (((F x) ᵥ* gramProduct F a) ᵥ* (gramProduct F b).transpose) := by
  change vecMulVec _ _ * gramProduct F (a ++ b.reverse) = _
  rw [gram_append,gram_reverse,vecMulVec_mul,vecMul_vecMul]

private theorem return_leg (u v : Fin r → ℝ) (A : Mat r r) :
    (u ᵥ* A.transpose) ⬝ᵥ v = u ⬝ᵥ (v ᵥ* A) := by rw [←dotProduct_mulVec,mulVec_transpose]

/-- Start with one open outer product and compose all remaining factors in order. -/
private theorem chain (u : Fin r → ℝ) (a : Fin k → Fin r → ℝ) (b : Fin (k+1) → Fin r → ℝ) :
    (vecMulVec u (b 0) * (List.ofFn (fun i : Fin k => vecMulVec (a i) (b i.succ))).prod).trace =
      (∏ i : Fin k, b i.castSucc ⬝ᵥ a i) * (b (Fin.last k) ⬝ᵥ u) := by
  induction k with
  | zero => simp [dotProduct_comm]
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,←Matrix.mul_assoc,vecMulVec_mul_vecMulVec,vecMulVec_smul,
      Matrix.smul_mul,trace_smul,smul_eq_mul,Fin.prod_univ_succ]
    change _ * (vecMulVec u ((fun j : Fin (k+1) => b j.succ) 0) * _).trace = _
    rw [ih (fun i : Fin k => a i.succ) (fun i : Fin (k+1) => b i.succ)]
    rw [←mul_assoc]
    rfl

private theorem cyclic_outers (pos : 0<k) (a b : Fin k → Fin r → ℝ) :
    (List.ofFn fun i => vecMulVec (a i) (b i)).prod.trace = ∏ i,b i ⬝ᵥ a (finRotate k i) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [List.ofFn_succ,List.prod_cons,chain (a 0) (fun i : Fin k => a i.succ) b,Fin.prod_univ_castSucc]
    have rot (i : Fin k) : finRotate (k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [finRotate_last,rot]

/-- Close a cycle of rectangular outer products. The inner product at the row join
is within a pair, and the one at the column join uses the next pair cyclically. -/
theorem alternating_outers {n m : ℕ} (hk : 0 < k) (a d : Fin k → Fin n → ℝ) (b c : Fin k → Fin m → ℝ) :
    (List.ofFn fun i => vecMulVec (a i) (b i) * vecMulVec (c i) (d i)).prod.trace =
      ∏ i, (b i ⬝ᵥ c i) * (d i ⬝ᵥ a (finRotate k i)) := by
  simp_rw [vecMulVec_mul_vecMulVec]
  rw [cyclic_outers hk]
  simp only [smul_dotProduct, smul_eq_mul]

theorem cycleWord_trace (f : U → Fin r → ℝ) (g : V → Fin r → ℝ)
    (ur : G k → U) (vr : G k → V) (us : G k → List U) (vs : G k → List V)
    (pos : 0<k) (row : ∀ i,ur (i,0)=ur (i,1)) (col : ∀ i,vr (i,1)=vr (finRotate k i,0)) :
    (∏ j,modeScalar f g ur vr us vs j) = (gramProduct (Sum.elim f g) (cycleWord ur vr us vs)).trace := by
  have left (x : List U) : gramProduct (Sum.elim f g) (x.map .inl) = gramProduct f x := by
    simp [gramProduct,List.map_map,Function.comp_def]
  have right (x : List V) : gramProduct (Sum.elim f g) (x.map .inr) = gramProduct g x := by
    simp [gramProduct,List.map_map,Function.comp_def]
  have word : gramProduct (Sum.elim f g) (cycleWord ur vr us vs) =
      (List.ofFn fun i => gramProduct (Sum.elim f g) (pairWord ur vr us vs i)).prod := by
    simp [gramProduct,cycleWord,List.map_ofFn,Function.comp_def]
  rw [word]
  simp only [pairWord,gram_append,gram_segment,Sum.elim_inl,Sum.elim_inr,left,right]
  rw [alternating_outers pos,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro i _
  simp only [Fin.prod_univ_two,return_leg,modeScalar,row,col,dotProduct_comm ((g _) ᵥ* gramProduct g _)]

end
end MatrixCompletion.Online.Register.DirectMoment.DirectEven
