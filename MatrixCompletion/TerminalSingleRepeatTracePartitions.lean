import MatrixCompletion.TerminalSingleRepeatCumulant
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Partition.Finpartition

/-! # Peeling the block of one distinguished draw position -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical
noncomputable section
variable {ι E : Type*} [DecidableEq ι] [Fintype E] [DecidableEq E]

def occurrenceMoment (p : ℝ) (s : Finset ι) (label : ι → E) :=
  ∏ e:E,drawMoment p (s.filter (fun i => label i=e)).card

def onBlock (label : ι → E) (B : Finset ι) := ∀ i∈B,∀j∈B,label i=label j

omit [DecidableEq ι] in
private theorem moment_subset_sum (p : ℝ) (s : Finset ι) :
    drawMoment p (s.card+1)=∑B∈s.powerset,drawCumulant p B.card*drawMoment p (s.card-B.card) := by
  rw [Finset.sum_powerset_apply_card (fun m => drawCumulant p m*drawMoment p (s.card-m)),
    ←Fin.sum_univ_eq_sum_range,drawMoment_cumulant]
  simp only [nsmul_eq_mul,mul_assoc]

theorem occurrenceMoment_insert (p : ℝ) (s : Finset ι) (i : ι) (hi : i∉s) (label : ι → E) :
    occurrenceMoment p (insert i s) label=
    ∑B∈s.powerset,if onBlock label (insert i B) then drawCumulant p B.card*occurrenceMoment p (s\B) label else 0 := by
  let e := label i
  let T := s.filter (fun j => label j=e)
  let Z := ∏ x∈Finset.univ.erase e,drawMoment p (s.filter (fun j => label j=x)).card
  have iffB (B : Finset ι) (bs : B⊆s) : onBlock label (insert i B) ↔ B⊆T := by
    constructor
    · intro h j hj; exact Finset.mem_filter.mpr ⟨bs hj,h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self ..)⟩
    · intro h; have col (j:ι) (hj : j∈insert i B) : label j=e := by
        rcases Finset.mem_insert.mp hj with rfl|m; exact rfl; exact (Finset.mem_filter.mp (h m)).2
      intro x hx y hy; exact (col x hx).trans (col y hy).symm
  have prodOut (u : Finset ι) (eq : ∀x:E,x≠e → u.filter (fun j => label j=x)=s.filter (fun j => label j=x)) :
      occurrenceMoment p u label=Z*drawMoment p (u.filter (fun j => label j=e)).card := by
    unfold occurrenceMoment; rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ e)]; congr 1
    exact Finset.prod_congr rfl fun x hx => by rw [eq x (Finset.ne_of_mem_erase hx)]
  have left : occurrenceMoment p (insert i s) label=Z*drawMoment p (T.card+1) := by
    rw [prodOut _ (fun x hx => by simp [Finset.filter_insert,e,Ne.symm hx] at *)]
    change _=Z*drawMoment p ((s.filter _).card+1)
    simp [Finset.filter_insert,e,hi]
  have part (B : Finset ι) (sub : B⊆T) : occurrenceMoment p (s\B) label=Z*drawMoment p (T.card-B.card) := by
    have other (x : E) (hx : x≠e) : (s\B).filter (fun j => label j=x)=s.filter (fun j => label j=x) := by
      ext j; simp only [Finset.mem_filter,Finset.mem_sdiff]; constructor
      · tauto
      · intro h; exact ⟨⟨h.1,fun b => hx (h.2.symm.trans (Finset.mem_filter.mp (sub b)).2)⟩,h.2⟩
    have same : (s\B).filter (fun j => label j=e)=T\B := by ext j; simp [T]; tauto
    rw [prodOut _ other,same,Finset.card_sdiff_of_subset sub]
  have select : s.powerset.filter (onBlock label <| insert i ·)=T.powerset := by
    ext B; simp only [Finset.mem_filter,Finset.mem_powerset]; constructor
    · rintro ⟨sub,yes⟩; exact (iffB B sub).mp yes
    · intro sub; have ss := sub.trans (Finset.filter_subset ..); exact ⟨ss,(iffB B ss).mpr sub⟩
  rw [left,←Finset.sum_filter,select,moment_subset_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun B hB => by rw [part B (Finset.mem_powerset.mp hB)]; ring

end
end MatrixCompletion.Online.Register
