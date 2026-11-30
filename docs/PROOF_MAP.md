# Proof map

Let $D=n_1+n_2$, write $M=U\Sigma V^{\mathsf T}$, and set $S=UV^{\mathsf T}$. The proof uses the final Bernoulli observation mask $\Omega$ twice. One estimate controls the sampling operator on the tangent space. The other controls the off-tangent part of a finite polynomial certificate. Both use the same deterministic bound on a cycle of rank-one matrices and the same moment calculation for centered Bernoulli draws. [Recovery theorem](../MatrixCompletion/RecoveryTheorem.lean) · [File index](FILE_INDEX.md)

## 1. The endpoint sampling error

Let $T=\{UB^{\mathsf T}+CV^{\mathsf T}\}$ be the tangent space and $P_T$ its orthogonal projection. The operator $R_\Omega$ multiplies observed entries by $1/p$ and sets all others to zero. Write $A_\Omega=P_T R_\Omega|_T$. The error $A_\Omega-I_T$ on $T$ is the restriction of a sum of rank-one operators, one per entry, weighted by centered Bernoulli draws. [Rank-one representation](../MatrixCompletion/RankOne.lean)

Write $u_e=P_TE_e$, so the coefficient at entry $e$ is $u_eu_e^{\mathsf T}$ and $\|u_e\|_F^2\le L=\mu r/n_1+\mu r/n_2$. Orthogonal projection and Parseval's identity in the matrix-unit basis give

$$
\sum_e|\langle u_e,Z\rangle|^2=\|P_TZ\|_F^2\le\|Z\|_F^2.
$$

This is Bessel's inequality with bound one. In a trace with $s$ positions, read off the block label at each position. Suppose the resulting word has $b$ distinct labels. Assigning an entry to each label makes every occurrence of that label the same rank-one matrix. The frame lemma sums these products over all assignments. Each repeat costs one factor of $L$, and the trace is taken in the full matrix space, so the bound is $n_1n_2L^{s-b}$. [Projected matrix units](../MatrixCompletion/DirectEndpoint.lean#L17) · [Shared trace lemma](../MatrixCompletion/CycleFrame.lean#L214)

Substitution into the dyadic trace-moment bound and Markov’s inequality gives

```math
\Pr\!\left(\|A_\Omega-I_T\|_{T\to T}>1/16\right)\le \tfrac12 D^{-3},
```

where the norm on $T$ is induced by the Frobenius norm. The Lean theorem `endpoint_moment_tail` bounds the full ambient operator. The degree-one moment has scale $1/64$, and Markov's inequality applies directly at $1/16$. [Endpoint contraction](../MatrixCompletion/DirectEndpoint.lean#L32) · [Dyadic moment bound](../MatrixCompletion/TerminalSingleRepeatTraceScale.lean#L29) · [Endpoint tail](../MatrixCompletion/EndpointMoment.lean#L17)

## 2. The whole cutoff polynomial

At depth $k=\lfloor\log_4 D\rfloor$, take the supported matrix $Y_k=R_\Omega\sum_{j=0}^{k-1}(I_T-A_\Omega)^j S$ as the certificate. Its off-tangent component is

```math
Q_k=(I-P_T)R_\Omega\sum_{j=0}^{k-1}(I_T-A_\Omega)^j S .
```

### The degree bound

Write $Z_{j-1}=(I_T-A_\Omega)^{j-1}S$. It lies in $T$, so the degree-$j$ contribution to $Q_k$ is $F_j=P_{T^\perp}B_j$, where $B_j=(R_\Omega-I)Z_{j-1}$. Each term of $B_j$ has $j$ centered Bernoulli factors, with entry positions allowed to repeat. The proof takes a moment of this whole matrix on the original mask. [Full degree and projection](../MatrixCompletion/DirectMomentWord.lean)

To bound $\|B_j\|_{\mathrm{op}}^{2t}$, expand the trace of $(B_j^{\mathsf T}B_j)^t$. It has $s=2tj$ draw positions. Choose one position and apply the scalar cumulant recursion to all occurrences of its entry. A term in the recursion picks $a$ partners for this position and restricts the signed coefficient to assignments on which their entries agree. Later blocks can still choose this entry. Removing the block costs $L^a$ because every partition of the remaining positions extends by this one block. A singleton contributes zero. With $n$ other positions available, the cumulant bound $|\kappa_{a+1}|\le a!(2/p)^a$ and $\binom na a!\le n^a$ control the sum over partners at this same induction step. [Draw recursion](../MatrixCompletion/TerminalSingleRepeatTracePartitions.lean#L24) · [One-block bound](../MatrixCompletion/TerminalSingleRepeatTraceCount.lean) · [Moment induction](../MatrixCompletion/TerminalSingleRepeatTraceTransfer.lean#L16)

### Closing the polynomial trace

For a product of rectangular outer products, the trace pairs adjacent vectors cyclically. Thus $\operatorname{tr}\prod_i (x_i y_i^{\mathsf T})(z_i w_i^{\mathsf T})=\prod_i\langle y_i,z_i\rangle\langle w_i,x_{i+1}\rangle$, with cyclic indices. Apply this first to the coordinate vectors in the root matrix units of a partition with $b$ blocks. The rows must agree within each transposed pair and the columns between consecutive pairs, including the last and first. For example, $\operatorname{tr}(E_{ab}^{\mathsf T}E_{ac}E_{dc}^{\mathsf T}E_{db})=1$. [Alternating outer products](../MatrixCompletion/EvenWord.lean#L99) · [Root equalities](../MatrixCompletion/EvenRoot.lean#L24)

Each of the $j-1$ tangent kernels in a factor has three terms. One contributes a row Gram inner product and forces equal columns, one contributes a column Gram inner product and forces equal rows, and one contributes both inner products. Fix a choice on every edge. Impose the required row and column equalities on the partition labels, including those from the matrix units. Every compatible assignment now amounts to one row index per row class and one column index per column class. [Three-term kernel](../MatrixCompletion/DirectMixedAdjacentKernel.lean#L17) · [Expansion over coordinate classes](../MatrixCompletion/EvenExpansion.lean#L131)

The rows of $U$ and $V$ lie in the same rank space $\mathbb R^r$. The last entry of each factor contributes $S_{ab}=\langle U_{a,:},V_{b,:}\rangle$, joining its row and column paths. At the other ends, the matrix-unit equalities join one factor to the next. Apply the same outer-product identity to the rank-space factors. The joins now give a single cyclic list of frame vectors. If $P_x=w_xw_x^{\mathsf T}$ for the vector at class $x$, the product of all the inner products is exactly the trace of the ordered product of the $P_x$ along this list. [Rank-space trace identity](../MatrixCompletion/EvenWord.lean#L106)

Give each coordinate class a register with an empty state and one state for each index in its frame. The block from all registers empty back to all empty sums over exactly the consistent assignments, even when labels interleave. For $P_a=w_aw_a^{\mathsf T}$, Bessel gives $\sum_a P_a\preceq I$, and $P_a^2\preceq L P_a$. On a class visited $m\ge2$ times, the first and last maps therefore have norm at most $\sqrt L$ each, and each interior visit costs at most $L$. A singleton has norm at most one. Multiplying the costs for a word of length $\ell$ on $h$ classes gives $L^{\ell-h}$. Its all-empty block acts in rank space, so taking its trace costs at most $r$. [One visit on the fixed space](../MatrixCompletion/CycleFrame.lean#L56) · [Cycle bound](../MatrixCompletion/CycleFrame.lean#L214)

Let $\delta$ count edges that contribute both inner products. Each inner edge contributes one visit, plus one more on those $\delta$ edges. The roots supply $2t$ visits, so $\ell=2tj+\delta=s+\delta$.

Make the row and column classes the vertices of a graph. Each partition block gives an edge joining its row and column vertices. Consecutive roots share a vertex. Along a factor, the two block edges at a singly active step meet at their unchanged coordinate. At each doubly active step, join their two row vertices by an additional edge. Every block can now be reached from its root, and the roots lie in one component. The graph has $h$ vertices and at most $b+\delta$ edges, so $h\le b+\delta+1$. Combined with $\ell=s+\delta$, this gives $\ell-h+1\ge s-b$. [Connected graph inequality](../MatrixCompletion/EvenCount.lean#L9) · [Connectivity of the coordinate classes](../MatrixCompletion/EvenCount.lean#L53)

Finally $r=\sum_a\|V_{a,:}\|^2\le n_2L$ and $L\le1$, so $rL^{\ell-h}\le n_2L^{s-b}$ for each choice of kernel terms. Summing over the $3^{2t(j-1)}$ choices gives the coefficient bound for the whole trace. [Degree contraction](../MatrixCompletion/DirectMomentTrace.lean#L104)

### From the trace to the degree bound

Choose a power of two $t$ with $4\log D<tj\le 8\log D$. The sampling assumption gives $(L/p)\log D\le 2^{-37}$. At this order the shared moment bound has dimension factor $n_2D^{-10}\le D^{-9}$ and gives $\mathbb E\|B_j\|_{\mathrm{op}}^{2t}\le D^{-9}(3^{j-1}/64^j)^{2t}$. Since $3^{j-1}/64^j\le 16^{-j}$ and $P_{T^\perp}$ contracts the operator norm, Markov's inequality at $4^{-j}$ gives

$$
\Pr(\|F_j\|_{\mathrm{op}}>4^{-j})\le D^{-9}4^{-2tj}\le D^{-9}16^{-j}.
$$

The last inequality uses only $t\ge1$, so each degree can use its own trace order. [Trace order](../MatrixCompletion/TerminalSingleRepeatTraceScale.lean) · [Degree tail](../MatrixCompletion/DirectMomentDegree.lean)

### Summing the degrees

On any mask where every degree meets its threshold, the triangle inequality gives $\|Q_k\|_{\mathrm{op}}\le\sum_{j=1}^k4^{-j}\le1/3$. Since $1/3<3/8$, exceeding $3/8$ requires at least one degree to exceed its threshold. The union bound on that same mask gives

$$
\Pr(\|Q_k\|_{\mathrm{op}}>3/8)\le D^{-9}\sum_{j=1}^k16^{-j}\le D^{-9}/15 .
$$

[Finite-mask probability bounds](../MatrixCompletion/BernoulliTails.lean) · [Cutoff polynomial tail](../MatrixCompletion/CutoffPolynomial.lean)

## 3. Recovery from the finite certificate

Put $\Delta=I_T-A_\Omega$. The tangent residual telescopes to $S-P_TY_k=\Delta^k S$. On the event $\|\Delta\|\le1/16$ its Frobenius norm is at most $16^{-k}\sqrt r$. The sampling hypothesis gives $\sqrt r/p\le D$, $k\ge3$ and $D<4^{k+1}$, hence $(2/p)\|\Delta^k S\|_F\le1/8$. [Finite certificate](../MatrixCompletion/FiniteCertificate.lean#L61)

Write a feasible perturbation as $H=T_0+N$ with $T_0=P_TH$ and $N=P_{T^\perp}H$. Since $R_\Omega H=0$, we have $A_\Omega T_0=-P_TR_\Omega N$. The tangent sampling bound gives $(15/16)\|T_0\|_F\le p^{-1}\|N\|_F$, and in particular $\|T_0\|_F\le (2/p)\|N\|_F$. Thus $H\ne0$ forces $N\ne0$. [Feasible perturbation bound](../MatrixCompletion/FiniteCertificate.lean#L39)

Support gives $\langle Y_k,H\rangle=0$. In the nuclear-norm inequality for $M+H$, the tangent residual can cost at most $\|\Delta^k S\|_F\|T_0\|_F\le\|N\|_*/8$, and the off-tangent certificate can cost at most $\|Q_k\|_{\mathrm{op}}\|N\|_*\le3\|N\|_*/8$. This leaves an increase of at least $\|N\|_*/2$, strictly positive for every nonzero feasible perturbation. The overall failure probability is at most $D^{-3}/2+D^{-9}/15\le D^{-3}$. At $p=1$ every entry is observed almost surely. [Nuclear-norm inequality](../MatrixCompletion/Foundations.lean#L237) · [Recovery theorem](../MatrixCompletion/RecoveryTheorem.lean)

The [preprint](../paper/optimal-matrix-completion.pdf) gives the two moment estimates and the deterministic certificate argument. Appendix A proves the square lower bound. Appendix B provides the formal statement and verification commands. The [full proof](../paper/full-proof/optimal-matrix-completion-full.pdf) derives the two trace contractions in Section 3. Appendix A proves the shared cycle estimate and counts the coordinate classes for the polynomial, Appendix B derives the probability bounds, and Appendix C proves the nuclear-norm inequality. Appendix D proves the square minimax lower bound for any randomized estimator. The lower bound uses independent row signs and a sparse equal-leverage frame. [Hard input](../MatrixCompletion/MinimaxConstruction.lean) · [Sign pairing](../MatrixCompletion/MinimaxSigns.lean) · [Verification record](VERIFICATION.md)
