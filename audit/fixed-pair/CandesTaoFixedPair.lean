import MatrixCompletion.Foundations

/-! # A counterexample to the fixed-pair conclusion of Candès–Tao, Theorem 1.7

At n = m = 4, r = μ₀ = 1 and δ = 2/5, condition (I.20) in the published
paper fails. Every two distinct admissible real matrices have collision
probability at most 81/256 under independent Bernoulli(1/4) sampling.
-/

namespace CandesTaoFixedPair
open MatrixCompletion Finset
open scoped RealInnerProductSpace BigOperators
noncomputable section

private def differences {m n : ℕ} (A B : Mat m n) : Sample m n := by
  classical exact univ.filter fun e => A e.1 e.2 ≠ B e.1 e.2

private theorem collision_iff {m n : ℕ} (A B : Mat m n) (Ω : Sample m n) :
    sampleProj Ω A = sampleProj Ω B ↔ ∀ e ∈ Ω, e ∉ differences A B := by
  classical
  constructor
  · intro eq e he
    have h := congrFun (congrFun eq e.1) e.2
    simpa [differences,sampleProj,he] using h
  · intro h
    ext i j
    by_cases hij : (i,j) ∈ Ω
    · simpa [sampleProj,hij,differences] using h (i,j) hij
    · simp [sampleProj,hij]

/-- Independent entry sampling misses the entire disagreement set exactly when the
two sampled matrices coincide. This formula also covers the empty disagreement set. -/
private theorem collision_probability {m n : ℕ} (p : ℝ) (A B : Mat m n) :
    eventProbability p (fun Ω => sampleProj Ω A = sampleProj Ω B) =
      (1-p)^(differences A B).card := by
  classical
  let D := differences A B
  let on (e : Entry m n) : ℝ := if e ∈ D then 0 else p
  have factor (e : Entry m n) : on e + (1-p) = if e ∈ D then 1-p else 1 := by
    by_cases h : e ∈ D <;> simp [on,h]
  have prod : (∏ e, (on e + (1-p))) = (1-p)^D.card := by simp_rw [factor]; simp
  rw [← prod,Fintype.prod_add]
  unfold eventProbability
  apply sum_congr rfl
  intro Ω _
  rw [prod_const,compl_eq_univ_sdiff,card_sdiff_of_subset (subset_univ Ω)]
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Entry]
  by_cases h : sampleProj Ω A = sampleProj Ω B
  · rw [if_pos h]
    have eq : (∏ e ∈ Ω, on e) = p^Ω.card := by
      rw [← prod_const (s := Ω) (b := p)]
      exact prod_congr rfl fun e he => if_neg ((collision_iff A B Ω).mp h e he)
    rw [eq]; rfl
  · have hh := mt (collision_iff A B Ω).mpr h
    push_neg at hh
    obtain ⟨e,he,hd⟩ := hh
    rw [if_neg h,prod_eq_zero he (show on e = 0 from if_pos hd),zero_mul]

abbrev Vec4 := EuclideanSpace ℝ (Fin 4)

private def column (A : Mat 4 4) (j : Fin 4) : Vec4 := WithLp.toLp 2 (fun i => A i j)
def columnSpace (A : Mat 4 4) : Submodule ℝ Vec4 :=
  Submodule.span ℝ (Set.range (column A))

/-- Equation (I.18) for n = 4 and μ₀r = 1, in orthogonal projection form. -/
def projectionBound (S : Submodule ℝ Vec4) : Prop :=
  ∀ i, ‖S.starProjection (EuclideanSpace.single i 1)‖ ≤ Real.sqrt (1/4)

/-- Includes every real matrix of rank at most one satisfying (I.18), including zero. -/
def admissible (A : Mat 4 4) : Prop :=
  A.rank ≤ 1 ∧ projectionBound (columnSpace A) ∧ projectionBound (columnSpace A.transpose)

private theorem column_mem (A : Mat 4 4) (j) : column A j ∈ columnSpace A :=
  Submodule.subset_span ⟨j,rfl⟩

/-- In a subspace with the stated leverage bound, three coordinates can carry
at most three quarters of the total squared norm. -/
private theorem eq_zero_of_coordinate {S : Submodule ℝ Vec4} (hS : projectionBound S)
    {x : Vec4} (hx : x ∈ S) (i : Fin 4) (hi : x i = 0) : x = 0 := by
  have bound (j : Fin 4) : ‖x j‖^2 ≤ (‖x‖/2)^2 := by
    let e : Vec4 := EuclideanSpace.single j 1
    have inner_eq : ⟪S.starProjection e,x⟫ = x j := by
      rw [S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hx]
      simp [e,EuclideanSpace.inner_single_left]
    have proj : ‖S.starProjection e‖ ≤ 1/2 := by
      convert hS j using 1; norm_num
    have cs := norm_inner_le_norm (𝕜 := ℝ) (S.starProjection e) x
    rw [inner_eq] at cs
    exact pow_le_pow_left₀ (norm_nonneg _) (cs.trans (by nlinarith [mul_le_mul_of_nonneg_right proj (norm_nonneg x)])) 2
  let rest := (univ : Finset (Fin 4)).erase i
  have sum_le := sum_le_sum (s := rest) fun j _ => bound j
  have count : rest.card = 3 := by simp [rest]
  have decomp := sum_erase_add (s := univ) (fun j => ‖x j‖^2) (mem_univ i)
  change (∑ j ∈ rest, ‖x j‖^2) + ‖x i‖^2 = ∑ j, ‖x j‖^2 at decomp
  rw [hi,norm_zero,zero_pow (by decide),add_zero,← EuclideanSpace.norm_sq_eq] at decomp
  rw [sum_const,count] at sum_le
  rw [decomp] at sum_le
  norm_num [nsmul_eq_mul] at sum_le
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x‖]))

private theorem matrix_zero_of_entry {A : Mat 4 4} (hA : admissible A) (a b : Fin 4)
    (hab : A a b = 0) : A = 0 := by
  have row := eq_zero_of_coordinate hA.2.2 (column_mem A.transpose a) b hab
  ext i j
  have hj := congrArg (fun v : Vec4 => v j) row
  have col := eq_zero_of_coordinate hA.2.1 (column_mem A j) a hj
  exact congrArg (fun v : Vec4 => v i) col

private theorem pivot_identity {A : Mat 4 4} (hA : admissible A) (a b i j : Fin 4) :
    A a b * A i j = A a j * A i b := by
  let v := A a b • column A j - A a j • column A b
  have hv : v ∈ columnSpace A := (columnSpace A).sub_mem
    ((columnSpace A).smul_mem _ (column_mem A j)) ((columnSpace A).smul_mem _ (column_mem A b))
  have at_a : v a = 0 := by change A a b * A a j - A a j * A a b = 0; ring
  have zero := eq_zero_of_coordinate hA.2.1 hv a at_a
  exact sub_eq_zero.mp (congrArg (fun w : Vec4 => w i) zero)

private theorem clean_coordinate (D : Sample 4 4) (small : D.card < 4) (f : Entry 4 4 → Fin 4) :
    ∃ k, ∀ e ∈ D, f e ≠ k := by
  classical
  by_contra! bad
  have all : univ ⊆ D.image f := by
    intro k _; obtain ⟨e,h,he⟩ := bad k; exact mem_image.mpr ⟨e,h,he⟩
  have h := (card_le_card all).trans card_image_le
  simp at h; omega

private theorem four_disagreements {A B : Mat 4 4} (hA : admissible A) (hB : admissible B)
    (hne : A ≠ B) : 4 ≤ (differences A B).card := by
  classical
  by_contra! small
  obtain ⟨a,ha⟩ := clean_coordinate _ small Prod.fst
  obtain ⟨b,hb⟩ := clean_coordinate _ small Prod.snd
  have row (j) : A a j = B a j := by
    by_contra h; exact ha (a,j) (by simp [differences,h]) rfl
  have col (i) : A i b = B i b := by
    by_contra h; exact hb (i,b) (by simp [differences,h]) rfl
  apply hne
  by_cases zero : A a b = 0
  · exact (matrix_zero_of_entry hA a b zero).trans (matrix_zero_of_entry hB a b ((row b).symm.trans zero)).symm
  · ext i j
    apply mul_left_cancel₀ zero
    calc
      A a b * A i j = A a j * A i b := pivot_identity hA a b i j
      _ = B a j * B i b := by rw [row,col]
      _ = A a b * B i j := by rw [row b, pivot_identity hB a b i j]

/-- Every fixed distinct admissible pair collides with probability at most 81/256. -/
theorem fixed_pair_collision_le {A B : Mat 4 4} (hA : admissible A) (hB : admissible B)
    (hne : A ≠ B) :
    eventProbability (1/4) (fun Ω => sampleProj Ω A = sampleProj Ω B) ≤ 81/256 := by
  rw [collision_probability]
  calc
    _ ≤ (1-(1/4:ℝ))^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (four_disagreements hA hB hne)
    _ = _ := by norm_num

/-- At the chosen parameters the explicit antecedent in the journal's (I.20)
holds, and even one fixed pair satisfying its collision conclusion is impossible. -/
theorem counterexample :
    let n : ℕ := 4
    let m : ℕ := 4
    let r : ℕ := 1
    let μ : ℝ := 1
    let δ : ℝ := 2/5
    let p : ℝ := m/(n:ℝ)^2
    (1 ≤ m ∧ m ≤ n ∧ 1 ≤ r ∧ r ≤ n ∧ 1 ≤ μ ∧ 0 < δ ∧ δ < 1/2) ∧
    m < (n:ℝ)^2 * (1-Real.exp (-(μ*r/n)*Real.log (n/(2*δ)))) ∧
    -Real.log (1-p) < μ*r/n * Real.log (n/(2*δ)) ∧
    ¬ ∃ A B : Mat n n, admissible A ∧ admissible B ∧ A ≠ B ∧
      δ ≤ eventProbability p (fun Ω => sampleProj Ω A = sampleProj Ω B) := by
  dsimp only
  have logbound := Real.log_lt_log (by norm_num : 0 < (5:ℝ)⁻¹)
    (by norm_num : (5:ℝ)⁻¹ < (3/4:ℝ)^4)
  rw [Real.log_inv,Real.log_pow] at logbound
  norm_num at logbound
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have expbound : Real.exp (-(1/4:ℝ)*Real.log 5) < 3/4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mp (by linarith)
    norm_num at expbound ⊢
    linarith
  · norm_num
    linarith
  · rintro ⟨A,B,hA,hB,hne,h⟩
    have upper := fixed_pair_collision_le hA hB hne
    norm_num at h upper
    linarith

/-- info: 'CandesTaoFixedPair.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counterexample

end
end CandesTaoFixedPair
