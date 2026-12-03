# Reading the formal statement

The rectangular recovery theorem uses the definitions in
[MatrixCompletion/Foundations.lean](../MatrixCompletion/Foundations.lean). The square minimax theorem at the end of this guide also defines the failure risk of a randomized decoder.

Mathlib, at the version used here, does not define the nuclear norm of a
matrix or incoherence, so these notions were defined for this project. They
are elementary: finite sums over matrix entries and finite sets of index
pairs, with no measure theory.

## The statement

[Foundations.lean, lines 333–339](../MatrixCompletion/Foundations.lean#L333-L339):

```lean
def InformationLimit : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n₁ n₂ r : ℕ) (M : Mat n₁ n₂) (S : CompactSVD M r) (μ p : ℝ),
        0 < n₁ → 0 < n₂ → 0 < r →
        1 ≤ μ → 0 ≤ p → p ≤ 1 → Incoherent S μ →
        C * μ * (r : ℝ) * Real.log ((n₁ : ℝ) + n₂) / (↑(min n₁ n₂) : ℝ) ≤ p →
        1 - Real.rpow ((n₁ : ℝ) + n₂) (-c) ≤ successProbability p M
```

`Real.log` is the natural logarithm and `Real.rpow x y` is $x^y$. Apart from
the fourteen definitions below, everything the statement refers to comes from
Mathlib.

## The definitions

### Matrices and sets of observed entries

[Lines 14–16](../MatrixCompletion/Foundations.lean#L14-L16):

```lean
abbrev Mat (n₁ n₂ : ℕ) := Matrix (Fin n₁) (Fin n₂) ℝ
abbrev Entry (n₁ n₂ : ℕ) := Fin n₁ × Fin n₂
abbrev Sample (n₁ n₂ : ℕ) := Finset (Entry n₁ n₂)
```

A `Sample` is the set $\Omega$ of observed positions.

### Compact singular value decomposition

[Lines 18–26](../MatrixCompletion/Foundations.lean#L18-L26):

```lean
structure CompactSVD {n₁ n₂ : ℕ} (M : Mat n₁ n₂) (r : ℕ) where
  U : Mat n₁ r
  V : Mat n₂ r
  σ : Fin r → ℝ
  orthU : U.transpose * U = 1
  orthV : V.transpose * V = 1
  positive : ∀ k, 0 < σ k
  reconstruct : M = U * Matrix.diagonal σ * V.transpose
```

A factorization $M = U\,\mathrm{diag}(\sigma)\,V^{\mathsf T}$ in which $U$
and $V$ have $r$ orthonormal columns and every $\sigma_k$ is positive. One
exists exactly when $M$ has rank $r$. The $\sigma_k$ need not be sorted or
distinct, and the theorem holds for every choice of the decomposition.

### Incoherence

[Lines 30–33](../MatrixCompletion/Foundations.lean#L30-L33):

```lean
def Incoherent (S : CompactSVD M r) (μ : ℝ) : Prop :=
  (∀ i, (∑ k, (S.U i k) ^ 2) ≤ μ * r / n₁) ∧
  (∀ j, (∑ k, (S.V j k) ^ 2) ≤ μ * r / n₂)
```

The standard incoherence condition of [CR09], with $\mu$ in the role usually
written $\mu_0$. No joint incoherence condition on $UV^{\mathsf T}$ is
imposed. Since the squared row norms of $U$ sum to $r$, the condition forces
$\mu\ge 1$, so the hypothesis `1 ≤ μ` in the theorem is redundant.

### Inner product, operator norm and nuclear norm

[Lines 35–36](../MatrixCompletion/Foundations.lean#L35-L36) and
[41–48](../MatrixCompletion/Foundations.lean#L41-L48):

```lean
def frobeniusInner (A B : Mat n₁ n₂) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

def OperatorNormLE (A : Mat n₁ n₂) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x : Fin n₂ → ℝ,
    (∑ i, (∑ j, A i j * x j) ^ 2) ≤ b ^ 2 * ∑ j, (x j) ^ 2

def nuclearNorm (M : Mat n₁ n₂) : ℝ :=
  sSup {z : ℝ | ∃ A : Mat n₁ n₂, OperatorNormLE A 1 ∧ z = frobeniusInner A M}
```

`OperatorNormLE A b` says that the spectral norm of $A$ is at most $b$.
Lean proves this is equivalent to $\lVert A\rVert \le b$ for Mathlib's
Euclidean operator norm. [Operator-norm equivalence](../MatrixCompletion/ReferenceDrift.lean#L10-L11)

`nuclearNorm M` is the supremum of $\langle A,M\rangle$ over all $A$ of
spectral norm at most one, the dual characterization of the nuclear norm.

- In Lean, `sSup` of a set of reals that is empty or unbounded above is $0$.
  Neither case occurs here: the set contains $0$ and is bounded above by
  $\sqrt{n_2}\,\lVert M\rVert_F$.
- For every compact SVD of $M$, Lean proves that this supremum equals
  $\sum_{k=1}^{r}\sigma_k$. [Nuclear-norm identity](../MatrixCompletion/Foundations.lean#L211-L223)

### Unique recovery

[Lines 53–58](../MatrixCompletion/Foundations.lean#L53-L58):

```lean
def AgreesOn (Ω : Sample n₁ n₂) (X M : Mat n₁ n₂) : Prop :=
  ∀ e ∈ Ω, X e.1 e.2 = M e.1 e.2

def UniqueRecovery (Ω : Sample n₁ n₂) (M : Mat n₁ n₂) : Prop :=
  ∀ X, AgreesOn Ω X M → X ≠ M → nuclearNorm M < nuclearNorm X
```

Every matrix $X\ne M$ that agrees with $M$ on $\Omega$ has strictly larger
nuclear norm, that is, $M$ is the unique minimizer of $\lVert X\rVert_*$
subject to $X_{ij}=M_{ij}$ for $(i,j)\in\Omega$.

### The sampling law

[Lines 64–65](../MatrixCompletion/Foundations.lean#L64-L65) and
[75–80](../MatrixCompletion/Foundations.lean#L75-L80):

```lean
def bernoulliWeight (p : ℝ) (Ω : Sample n₁ n₂) : ℝ :=
  p ^ Ω.card * (1 - p) ^ (n₁ * n₂ - Ω.card)

def eventProbability (p : ℝ) (E : Sample n₁ n₂ → Prop) : ℝ := by
  classical
  exact ∑ Ω : Sample n₁ n₂, if E Ω then bernoulliWeight p Ω else 0

def successProbability (p : ℝ) (M : Mat n₁ n₂) : ℝ :=
  eventProbability p (fun Ω => UniqueRecovery Ω M)
```

`bernoulliWeight p Ω` is $p^{|\Omega|}(1-p)^{n_1n_2-|\Omega|}$, and the
probability of an event is the sum of these weights over the sets $\Omega$ in
it.

- That the weights sum to one is `sum_bernoulliWeight`
  ([line 71](../MatrixCompletion/Foundations.lean#L71)).
- The exponent `n₁ * n₂ - Ω.card` uses truncated subtraction of natural
  numbers, which never truncates here.

## Remarks

- Only independent Bernoulli sampling is covered. The transfer to a fixed
  number of entries drawn uniformly at random is not formalized.
- The public theorem uses $C=2^{38}$ and $c=3$. The recovery audit checks both
  witnesses against the compiled theorem. [Witness check](../audit/recovery/ReleasedStatement.lean)
- [ProofAudit.lean](../audit/ProofAudit.lean) restates the theorem without the
  `InformationLimit` abbreviation. Running `bash audit/check.sh` checks the
  public theorem against that statement.
- `Foundations.lean` imports only Mathlib and declares no notation, instances
  or attributes, so nothing in the proof files can change what the statement
  means.
- The repository does not yet include a separate statement file for Lean's
  Comparator.

## The square minimax bound

For every randomized decoder, `Minimax.square_minimax_lower_bound` gives a fixed real square matrix with a compact SVD of rank $r$ and the same leverage bounds used in the recovery theorem. For $1\le r\le n/4$, $1\le\mu\le n/r$ and $0\le p\le\min(1/2,\mu r\log(n)/(16n))$, its failure probability is at least $(1-e^{-\sqrt n/2})/2$. The decoder receives the mask and the zero-filled observations. Its output can have any probability law on real matrices. The risk sums its conditional error over the independent Bernoulli masks. [Decoder and risk](../MatrixCompletion/MinimaxSigns.lean) · [Finite theorem](../MatrixCompletion/MinimaxLowerBound.lean)

References are listed in the [README](../README.md#references).
