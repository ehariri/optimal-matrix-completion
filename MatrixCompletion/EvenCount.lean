import MatrixCompletion.TerminalProperHiddenAxisExpansion

/-! Count the row and column classes of a rectangular trace by its connected incidence graph. -/

namespace MatrixCompletion.Online.Register.DirectMoment.DirectEven
open scoped BigOperators
/-- A connected family of indexed edges has at most one more vertex than edge labels.
Passing to its simple graph discards loops and identifies parallel edges. -/
private theorem card_le_edges_of_cut {V ι : Type*} [Fintype V] [Fintype ι] (e : ι → V × V)
    (connect : ∀ f : V → Prop, (∀ i, f (e i).1 = f (e i).2) → ∀ a b, f a = f b) :
    Fintype.card V ≤ Fintype.card ι + 1 := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr hv =>
    let edge (i : ι) := Sym2.mk (e i)
    let G := SimpleGraph.fromEdgeSet (Set.range edge)
    have connected : G.Connected := by
      refine ⟨fun a b => (connect (G.Reachable a) (fun i => ?_) a b).mp .rfl⟩
      have path : G.Reachable (e i).1 (e i).2 := by
        obtain h | h := eq_or_ne (e i).1 (e i).2
        · rw [h]
        · exact SimpleGraph.Adj.reachable (G := G) ⟨⟨i, rfl⟩, h⟩
      exact propext ⟨fun h => h.trans path, fun h => h.trans path.symm⟩
    have sub : G.edgeSet ⊆ Set.range edge := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.diff_subset
    have bound := (Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)).trans (Finite.card_range_le edge)
    simpa only [Nat.card_eq_fintype_card] using connected.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right bound 1)

variable {X U V : Type*} {q : ℕ}

/-- A value preserved by each step of a finite path is constant along it. -/
private theorem along {A : Type*} {n : ℕ} (f : Fin (n+1) → A)
    (step : ∀ j : Fin n, f j.castSucc = f j.succ) (j : Fin (n+1)) : f 0 = f j :=
  Fin.induction rfl (fun i h => h.trans (step i)) j

/-- The alternating root pairs are connected by their shared coordinates. -/
private theorem roots_join {A : Type*} {k : ℕ} (f : Fin k × Fin 2 → A)
    (pair : ∀ i, f (i,0) = f (i,1)) (next : ∀ i, f (i,1) = f (finRotate k i,0))
    (g h : Fin k × Fin 2) : f g = f h := by
  cases k with
  | zero => exact g.1.elim0
  | succ n =>
    have root (i : Fin (n+1)) : f (0,0) = f (i,0) := along (fun a => f (a,0)) (fun j => by
      simpa only [show finRotate (n+1) j.castSucc = j.succ from finRotate_of_lt j.isLt] using (pair j.castSucc).trans (next j.castSucc)) i
    have visit (a : Fin (n+1) × Fin 2) : f (0,0) = f a := by
      obtain ⟨i,j⟩ := a; fin_cases j
      · exact root i
      · exact (root i).trans (pair i)
    exact (visit g).symm.trans (visit h)

/-- Each block joins its row and column classes. The edge budget also provides
bridges between successive blocks when both coordinates change. -/
theorem even_class_count {k : ℕ} [Fintype X] [Fintype U] [Fintype V]
    (u : X → U) (v : X → V) (hu : Function.Surjective u) (hv : Function.Surjective v)
    (z : Fin k × Fin 2 → Fin (q+1) → X) (cover : ∀ x, ∃ g i, z g i = x)
    (cost : Fin k × Fin 2 → Fin q → ℕ)
    (row : ∀ i,u (z (i,0) 0)=u (z (i,1) 0)) (col : ∀ i,v (z (i,1) 0)=v (z (finRotate k i,0) 0))
    (both : ∀ g i, u (z g i.castSucc) ≠ u (z g i.succ) →
      v (z g i.castSucc) ≠ v (z g i.succ) → 1 ≤ cost g i) :
    Fintype.card U + Fintype.card V ≤ Fintype.card X + (∑ g, ∑ i, cost g i) + 1 := by
  let rowVertex (x : X) : U ⊕ V := .inl (u x)
  let colVertex (x : X) : U ⊕ V := .inr (v x)
  let Bridges := Σ g, Σ i, Fin (cost g i)
  let edge : X ⊕ Bridges → (U ⊕ V) × (U ⊕ V) := Sum.elim (fun x => (rowVertex x, colVertex x))
    (fun ⟨g,i,_⟩ => (rowVertex (z g i.castSucc), rowVertex (z g i.succ)))
  suffices connected : ∀ f : U ⊕ V → Prop, (∀ e, f (edge e).1 = f (edge e).2) → ∀ a b, f a = f b by
    simpa [Bridges,Fintype.card_sum] using card_le_edges_of_cut edge connected
  -- Every cut that is constant along edges is constant on all vertices.
  intro color same
  have incident (x : X) : color (rowVertex x) = color (colVertex x) := same (.inl x)
  have shareCol {x y : X} (eq : v x = v y) : color (rowVertex x) = color (rowVertex y) :=
    (incident x).trans ((congrArg (fun b => color (.inr b)) eq).trans (incident y).symm)
  have path (g i) : color (rowVertex (z g 0)) = color (rowVertex (z g i)) := by
    refine along (fun j => color (rowVertex (z g j))) (fun j => ?_) i
    by_cases r : u (z g j.castSucc) = u (z g j.succ)
    · exact congrArg (fun a => color (.inl a)) r
    by_cases c : v (z g j.castSucc) = v (z g j.succ)
    · exact shareCol c
    · exact same (.inr ⟨g,j,⟨0,both g j r c⟩⟩)
  have blocks (x y : X) : color (rowVertex x) = color (rowVertex y) := by
    obtain ⟨g,i,rfl⟩ := cover x
    obtain ⟨h,j,rfl⟩ := cover y
    have roots := roots_join (fun a => color (rowVertex (z a 0)))
      (fun t => congrArg (fun a => color (.inl a)) (row t)) (fun t => shareCol (col t)) g h
    exact (path g i).symm.trans (roots.trans (path h j))
  have vertex (w : U ⊕ V) : ∃ x, color w = color (rowVertex x) := by
    cases w with
    | inl a => obtain ⟨x,rfl⟩ := hu a; exact ⟨x,rfl⟩
    | inr b => obtain ⟨x,rfl⟩ := hv b; exact ⟨x,(incident x).symm⟩
  intro a b
  obtain ⟨x,hx⟩ := vertex a
  obtain ⟨y,hy⟩ := vertex b
  exact hx.trans ((blocks x y).trans hy.symm)

section Mode
open AxisRegister VisibleSampling.HiddenAxis
open private axis other from MatrixCompletion.DirectMixedAdjacentKernel
variable [Fintype X] [Fintype U] [Fintype V] {k : ℕ}

omit [Fintype X] in
/-- Count the extra copy of every edge active on both axes. -/
private theorem active_length (z : Fin (q+1) → X) (s : Fin q → Fin 3) :
    (targets z (rowMode s)).length + (targets z (colMode s)).length =
      q + ∑ i, if s i = 2 then 1 else 0 := by
  have each (t : Fin 3) : ((if axis t then 1 else 0)+(if other t then 1 else 0):ℕ) =
      1+(if t=2 then 1 else 0) := by fin_cases t <;> decide
  rw [targets_length,targets_length,← Finset.sum_add_distrib]
  simp [rowMode,colMode,each,Finset.sum_add_distrib]

/-- The rank trace costs at most one column dimension times one additional power of
leverage. Combining that power with the repeated row and column frame visits
gives the required leverage exponent of the trace partition. -/
theorem even_mode_exponent (u : X → U) (v : X → V) (hu : Function.Surjective u) (hv : Function.Surjective v)
    (z : Fin k × Fin 2 → Fin (q+1) → X) (cover : ∀ x, ∃ g i, z g i = x) (s : Fin k × Fin 2 → Fin q → Fin 3)
    (row : ∀ i, u (z (i,0) 0)=u (z (i,1) 0)) (col : ∀ i, v (z (i,1) 0)=v (z (finRotate k i,0) 0))
    (rowInactive : ∀ g,respects (z g) (rowMode (s g)) u)
    (colInactive : ∀ g,respects (z g) (colMode (s g)) v) :
    (2*k)*(q+1) - Fintype.card X ≤
      (2*k + (∑ g, ((targets (z g) (rowMode (s g))).length + (targets (z g) (colMode (s g))).length))
        - (Fintype.card U + Fintype.card V)) + 1 := by
  classical
  let cost (g : Fin k × Fin 2) (i : Fin q) : ℕ := if s g i=2 then 1 else 0
  have both (t : Fin 3) : axis t ≠ false → other t ≠ false → t=2 := by fin_cases t <;> decide
  have budget := even_class_count u v hu hv z cover cost row col (fun g i row col => by
    have hit := both (s g i) (mt (rowInactive g i) row) (mt (colInactive g i) col)
    simp [cost,hit])
  have total : (∑ g, ((targets (z g) (rowMode (s g))).length + (targets (z g) (colMode (s g))).length)) =
      (2*k)*q + ∑ g, ∑ i,cost g i := by
    simp only [active_length,Finset.sum_add_distrib,cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm k 2]
  rw [total,Nat.mul_add,Nat.mul_one]; omega

end Mode
end MatrixCompletion.Online.Register.DirectMoment.DirectEven
