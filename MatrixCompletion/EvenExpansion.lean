import MatrixCompletion.TerminalProperHiddenAxisExpansion
import MatrixCompletion.EvenRoot

/-! Expand all the paths at once. On each axis an inactive edge, or a shared
root coordinate from the rectangular trace, identifies two labels. Passing
to the quotient sums every compatible assignment exactly once. -/
namespace MatrixCompletion.Online.Register.DirectMoment.DirectEven
open Matrix AxisRegister VisibleSampling.HiddenAxis
open scoped BigOperators Classical
noncomputable section
variable {X : Type*} {k q m n r : ℕ}

private def rel (z : (Fin k × Fin 2) → Fin (q+1) → X) (b : (Fin k × Fin 2) → Fin q → Bool)
    (edge : Fin k → (Fin k × Fin 2) × (Fin k × Fin 2)) (x y : X) : Prop :=
  (∃ g, identityEdge (z g) (b g) x y) ∨ (∃ i, x=z (edge i).1 0 ∧ y=z (edge i).2 0)

abbrev CycleAxis (z : (Fin k × Fin 2) → Fin (q+1) → X) (b : (Fin k × Fin 2) → Fin q → Bool)
    (edge : Fin k → (Fin k × Fin 2) × (Fin k × Fin 2)) := Quot (rel z b edge)
instance [Fintype X] (z : (Fin k × Fin 2) → Fin (q+1) → X) (b : (Fin k × Fin 2) → Fin q → Bool)
    (edge : Fin k → (Fin k × Fin 2) × (Fin k × Fin 2)) : Fintype (CycleAxis z b edge) := Fintype.ofFinite _

private abbrev rowLinks (i : Fin k) : (Fin k × Fin 2) × (Fin k × Fin 2) := ((i,0),(i,1))
private abbrev colLinks (i : Fin k) : (Fin k × Fin 2) × (Fin k × Fin 2) := ((i,1),(finRotate k i,0))
abbrev RClass (z : (Fin k × Fin 2) → Fin (q+1) → X) (s : (Fin k × Fin 2) → Fin q → Fin 3) :=
  CycleAxis z (fun g => rowMode (s g)) rowLinks
abbrev CClass (z : (Fin k × Fin 2) → Fin (q+1) → X) (s : (Fin k × Fin 2) → Fin q → Fin 3) :=
  CycleAxis z (fun g => colMode (s g)) colLinks
def rTag (z : (Fin k × Fin 2) → Fin (q+1) → X) (s : (Fin k × Fin 2) → Fin q → Fin 3) : X → RClass z s := Quot.mk _
def cTag (z : (Fin k × Fin 2) → Fin (q+1) → X) (s : (Fin k × Fin 2) → Fin q → Fin 3) : X → CClass z s := Quot.mk _

section
variable (z : (Fin k × Fin 2) → Fin (q+1) → X) (s : (Fin k × Fin 2) → Fin q → Fin 3)

theorem rTag_onto : Function.Surjective (rTag z s) := Quot.mk_surjective
theorem cTag_onto : Function.Surjective (cTag z s) := Quot.mk_surjective

theorem rTag_inactive (g : (Fin k × Fin 2)) : respects (z g) (rowMode (s g)) (rTag z s) :=
  fun j h => Quot.sound (Or.inl ⟨g,j,h,rfl,rfl⟩)
theorem cTag_inactive (g : (Fin k × Fin 2)) : respects (z g) (colMode (s g)) (cTag z s) :=
  fun j h => Quot.sound (Or.inl ⟨g,j,h,rfl,rfl⟩)

theorem rRoot (i : Fin k) : rTag z s (z (i,0) 0) = rTag z s (z (i,1) 0) :=
  Quot.sound (Or.inr ⟨i,rfl,rfl⟩)
theorem cRoot (i : Fin k) : cTag z s (z (i,1) 0) = cTag z s (z (finRotate k i,0) 0) :=
  Quot.sound (Or.inr ⟨i,rfl,rfl⟩)
end

private def valid {Y : Type*} (z : (Fin k × Fin 2) → Fin (q+1) → X) (b : (Fin k × Fin 2) → Fin q → Bool)
    (edge : Fin k → (Fin k × Fin 2) × (Fin k × Fin 2)) (f : X → Y) :=
  (∀ g,respects (z g) (b g) f) ∧ ∀ i,f (z (edge i).1 0)=f (z (edge i).2 0)

private def cycleAssignment {Y : Type*} (z : (Fin k × Fin 2) → Fin (q+1) → X) (b : (Fin k × Fin 2) → Fin q → Bool)
    (edge : Fin k → (Fin k × Fin 2) × (Fin k × Fin 2)) : (CycleAxis z b edge → Y) ≃ {f : X → Y // valid z b edge f} where
  toFun f := ⟨f ∘ Quot.mk _, fun g t h => congrArg f (Quot.sound (Or.inl ⟨g,t,h,rfl,rfl⟩)),
    fun i => congrArg f (Quot.sound (Or.inr ⟨i,rfl,rfl⟩))⟩
  invFun f := Quot.lift f.val (by
    rintro _ _ (⟨g,t,h,rfl,rfl⟩|⟨i,rfl,rfl⟩)
    · exact f.property.1 g t h
    · exact f.property.2 i)
  left_inv f := by funext x; exact Quot.inductionOn x (fun _ => rfl)
  right_inv _ := rfl

private theorem axisSum [Fintype X] {Y : Type*} [Fintype Y] (z : (Fin k × Fin 2) → Fin (q+1) → X)
    (b : (Fin k × Fin 2) → Fin q → Bool) (edge : Fin k → (Fin k × Fin 2) × (Fin k × Fin 2)) (F : (X → Y) → ℝ) :
    (∑ f : X → Y, if valid z b edge f then F f else 0) =
    ∑ t : CycleAxis z b edge → Y, F (t ∘ Quot.mk _) := by
  rw [← (cycleAssignment (Y:=Y) z b edge).symm.sum_comp (fun t => F (t ∘ Quot.mk _))]
  change _ = ∑ f : {f : X → Y // valid z b edge f}, F f.val
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) F

open private walk path_expansion from MatrixCompletion.TerminalProperHiddenAxisExpansion

private def pathProduct {M : Mat m n} (S : CompactSVD M r) (z : (Fin k × Fin 2) → Fin (q+1) → X)
    (s : (Fin k × Fin 2) → Fin q → Fin 3) (a : X → Fin m) (b : X → Fin n) :=
  ∏ g, frameRow S.U (a (z g 0)) ((targets (z g) (rowMode (s g))).map a) ⬝ᵥ
       frameRow S.V (b (z g 0)) ((targets (z g) (colMode (s g))).map b)

/-- Restrict the product of the path scalars to assignments of the quotient classes. -/
def modeValue {M : Mat m n} (S : CompactSVD M r) (z : (Fin k × Fin 2) → Fin (q+1) → X)
    (s : (Fin k × Fin 2) → Fin q → Fin 3) (a : RClass z s → Fin m) (b : CClass z s → Fin n) :=
  pathProduct S z s (a ∘ rTag z s) (b ∘ cTag z s)

section
variable (z : (Fin k × Fin 2) → Fin (q+1) → X) (s : (Fin k × Fin 2) → Fin q → Fin 3)
    (cover : ∀ x,∃ g i,z g i=x)

include cover
theorem rCovered (a : RClass z s) : ∃ g, a=rTag z s (z g 0) ∨
    a ∈ (targets (z g) (rowMode (s g))).map (rTag z s) := by
  obtain ⟨x,rfl⟩ := rTag_onto z s a
  obtain ⟨g,i,rfl⟩ := cover x
  exact ⟨g,root_or_target _ _ _ (rTag_inactive z s g) i⟩

theorem cCovered (a : CClass z s) : ∃ g, a=cTag z s (z g 0) ∨
    a ∈ (targets (z g) (colMode (s g))).map (cTag z s) := by
  obtain ⟨x,rfl⟩ := cTag_onto z s a
  obtain ⟨g,i,rfl⟩ := cover x
  exact ⟨g,root_or_target _ _ _ (cTag_inactive z s g) i⟩
end

private theorem expandTerm {M : Mat m n} (S : CompactSVD M r) (z : (Fin k × Fin 2) → Fin (q+1) → X)
    (y : X → Entry m n) :
    cycleTerm S (fun g => y ∘ z g) =
      ∑ s : (Fin k × Fin 2) → Fin q → Fin 3, (∏ g,modeSign (s g)) *
        if valid z (fun g => rowMode (s g)) rowLinks (Prod.fst ∘ y) ∧
           valid z (fun g => colMode (s g)) colLinks (Prod.snd ∘ y)
        then pathProduct S z s (Prod.fst ∘ y) (Prod.snd ∘ y) else 0 := by
  let root := rootCycle (fun g => y (z g 0))
  change (if root then ∏ g, directPathCoeff S q (y (z g 0)) (Fin.tail (y ∘ z g)) else 0) = _
  have restrictDot (R C : Prop) [Decidable R] [Decidable C] (u v : Fin r → ℝ) :
      (if R then u else 0) ⬝ᵥ (if C then v else 0) = if R ∧ C then u ⬝ᵥ v else 0 := by
    by_cases R <;> by_cases C <;> simp [*]
  simp_rw [path_expansion,walk,restrictDot]
  rw [Fintype.prod_sum,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.prod_mul_distrib,Fintype.prod_ite_zero]
  let allOK := ∀ g, respects (z g) (rowMode (s g)) (Prod.fst ∘ y) ∧
                      respects (z g) (colMode (s g)) (Prod.snd ∘ y)
  let ok := valid z (fun g => rowMode (s g)) rowLinks (Prod.fst ∘ y) ∧
            valid z (fun g => colMode (s g)) colLinks (Prod.snd ∘ y)
  have agree : ok ↔ root ∧ allOK := by
    simp only [ok,valid,root,rootCycle,allOK,Function.comp_apply,forall_and]
    tauto
  change (if root then _ * (if allOK then _ else 0) else 0) = _ * (if ok then _ else 0)
  rw [if_congr agree rfl rfl]
  by_cases hr : root <;> simp [hr,pathProduct]

/-- Expansion of the whole rectangular cycle. Each quotient assignment fixes one
value per equality class across all the paths. The sign stays outside both assignment sums. -/
theorem evenModeExpansion [Fintype X] {M : Mat m n} (S : CompactSVD M r)
    (z : (Fin k × Fin 2) → Fin (q+1) → X) :
    (∑ y : X → Entry m n, cycleTerm S (fun g => y ∘ z g)) =
      ∑ s : (Fin k × Fin 2) → Fin q → Fin 3, (∏ g,modeSign (s g)) *
        ∑ a : RClass z s → Fin m,∑ b : CClass z s → Fin n, modeValue S z s a b := by
  simp_rw [expandTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [← Finset.mul_sum]
  congr 1
  let split := Equiv.arrowProdEquivProdArrow X (fun _ => Fin m) (fun _ => Fin n)
  rw [← split.symm.sum_comp, Fintype.sum_prod_type]
  let R (a : X → Fin m) := valid z (fun g => rowMode (s g)) rowLinks a
  let C (b : X → Fin n) := valid z (fun g => colMode (s g)) colLinks b
  change (∑ a : X → Fin m,∑ b : X → Fin n,if R a ∧ C b then pathProduct S z s a b else 0)=_
  simp_rw [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
  change (∑ a, if valid z _ rowLinks a then ∑ b, if C b then pathProduct S z s a b else 0 else 0)=_
  rw [axisSum]
  apply Finset.sum_congr rfl; intro a _
  exact axisSum z (fun g => colMode (s g)) colLinks (pathProduct S z s (a ∘ rTag z s))

end
end MatrixCompletion.Online.Register.DirectMoment.DirectEven
