import MatrixCompletion.EvenExpansion

/-! The rectangular trace identifies rows within each pair and columns between
successive pairs. The last column also has to meet the first. -/
namespace MatrixCompletion.FrameBoundaryCheck
open Online Online.Register Online.Register.DirectMoment.DirectEven
open scoped BigOperators Classical
noncomputable section

private abbrev G := Fin 2 × Fin 2
private def corner (g : G) : Entry 2 3 :=
  if g.1=0 then (if g.2=0 then (0,0) else (0,2))
           else (if g.2=0 then (1,2) else (1,0))

/-- The two middle column coordinates and the two outside ones agree separately. -/
example {r} {M : Mat 2 3} (S : CompactSVD M r) :
    cycleTerm (q:=0) S (fun g _ => corner g) = ∏ g,pathValue (q:=0) S (fun _ => corner g) :=
  if_pos (by unfold rootCycle; decide : rootCycle corner)

/-- Each of the three independent boundary failures kills the product. -/
private def change (g₀ : G) (v : Entry 2 3) (g : G) := if g=g₀ then v else corner g

example {r} {M : Mat 2 3} (S : CompactSVD M r) :
    cycleTerm (q:=0) S (fun g _ => change (0,1) (1,2) g)=0 :=
  if_neg (by unfold rootCycle; decide : ¬rootCycle (change (0,1) (1,2)))

example {r} {M : Mat 2 3} (S : CompactSVD M r) :
    cycleTerm (q:=0) S (fun g _ => change (1,0) (1,1) g)=0 :=
  if_neg (by unfold rootCycle; decide : ¬rootCycle (change (1,0) (1,1)))

example {r} {M : Mat 2 3} (S : CompactSVD M r) :
    cycleTerm (q:=0) S (fun g _ => change (1,1) (1,1) g)=0 :=
  if_neg (by unfold rootCycle; decide : ¬rootCycle (change (1,1) (1,1)))

/-- Distinct physical labels on an inactive row edge share a single summation
coordinate, including when this edge crosses an alternating-trace row boundary. -/
example {X : Type*} (z : G → Fin 2 → X) (s : G → Fin 1 → Fin 3)
    (off : VisibleSampling.HiddenAxis.rowMode (s (0,0)) 0=false)
    (a : RClass z s → Fin 2) :
    a (rTag z s (z (0,0) 1)) = a (rTag z s (z (0,1) 0)) := by
  apply congrArg a
  exact ((rTag_inactive z s (0,0) 0 off).symm).trans (rRoot z s 0)

end
end MatrixCompletion.FrameBoundaryCheck
