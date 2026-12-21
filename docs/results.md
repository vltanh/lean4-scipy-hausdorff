# Results and proof coverage

[Manuscript](paper/main.pdf) · [Challenge](../Palomar/Challenge.lean) · [Solution](../Palomar/Solution.lean) · [Verification](verification.md)

## Reading the statements

$T_n$ counts every tested pair, including a hit on the last target. $H_i$ is the maximum of the nearest-target distances of the first $i$ queries, with $H_0=0$. Every row scans the same target list from its beginning. An oracle chooses orders after seeing the data. Its computational cost is excluded.

The [definitions](../Hausdorff/Defs.lean) use lists with multiplicities and natural distance codes. Statements below use ordinary expectations for readability. Lean clears the denominator in the expectation inequality, leaving a sum over word pairs. Public results are `HD.Results.name` in the comparison and `HD.name` in the library.

## Manuscript index

The links lead to the statements in the LaTeX source. The coverage column applies to the claim in that row.

| Source | Claim | Coverage |
| --- | --- | --- |
| [Theorem 1.1](paper/main.tex#L43) | For independent uniform samples in the unit cube and data-independent orders, $T_n\log n/n^2\to d/2^{d-1}$ in $L^1$ and probability. Simultaneously over orders the lower coefficient is $d/2^d-\epsilon$ with high probability. | Paper |
| [Theorem 2.1](paper/main.tex#L70) | For $n=2m+1$, $m\ge2$, disjoint planar sets have distinct cross-distances and both directed distances one. In independent uniform orders the forward mean lies in $[nL_n,nL_n+2(n-1)]$, where $L_n=\sum_{i=1}^n1/i$. Reverse work is at least $m(m+1)/2$ in every order. At least $2m^2$ pairs lie below one. | Paper and [finite tests](../experiments/check.py) |
| [Proposition 3.1](paper/main.tex#L91) | If uniform queries are independent of the targets and $\omega_dr_n^d=c\log n/n$ covers the queries with high probability, every order has lower coefficient $1/(2c)-\epsilon$, even starting at the answer. | Paper |
| [Theorem 4.1](paper/main.tex#L141) | Fixed translations with continuous positive query and target densities give the [face and corner laws](#translation-law) in relative $L^1$ error. | Paper |
| [Lemma 5.1](paper/main.tex#L180) | The target mass near a farthest face is comparable to $(\delta+\lVert s\rVert)^\alpha$. Equations (2)–(4) give the local coefficient and the corner expansion. | Paper |
| [Lemma 5.2](paper/main.tex#L216) | At $\delta=(c\log n/(Kn))^{1/\alpha}$, the final threshold is below or at $R(\delta)$ with high probability for $c>C$. For $c<C$, the threshold after $\lfloor n/\log^2 n\rfloor$ queries falls short with probability at most $\exp(-n^\gamma)$ for some $\gamma>0$. | Paper |
| [Lemma 6.1](paper/main.tex#L252) | Capped waits on a common iid list have nonpositive covariance for disjoint hit sets and covariance at most $1/\max(p,q)^2$ for positive hit probabilities $p,q$. | Paper |
| [Proposition 6.2](paper/main.tex#L266) | For a deterministic radius at that scale, $k>0$ and a deterministic row set of size asymptotic to $n$, work divided by $n\delta^{-k/2}$ converges in $L^2$ to $(J/K)\int f(0,u)/g(0,u)\,du$. | Paper |
| [Theorem 8.1](paper/fluctuations.tex#L4) | In the uniform square, $(\log n)^2T_n/n^2-\log n$ converges in law and in its first two moments to $-\int_0^1 M(t)\,dt$. The limit has mean $1-\gamma_{\rm E}$ and variance one. | Paper and [numerical checks](../experiments/fluctuations.py) |
| [Theorem 9.1](paper/finite.tex#L2) | For distinct row minima the maximum permutation mean is $n(n+1)/2+(n-1)L_n/2$. A line example attains it and has minimum work $n(n+1)/2$. Another line example costs $n^2$ in all orders. | Lean proves the line bounds, attainment of the minimum and absence of ties in the separated family. The mean is on paper. |
| [Theorem 9.2](paper/finite.tex#L17) | For independent uniform words under the [cell hypotheses](#finite-cell-bound), $\mathbb E T_n\ge nj/4$. | Lean for the product average. The extension to dependent words with uniform marginals is on paper. |
| [Theorem 10.1](paper/optimal.tex#L13) | On independent uniform cube samples the optimum satisfies $T_n^*\log n/n^2\to \gamma_d/c_d$ in $L^1$ and probability, where $c_d=2^{d-1}/d$. | Paper. Lean proves the finite reduction preceding the theorem. |
| [Theorem 11.1](paper/extensions.tex#L3) | Nested iid sequences in their original order satisfy the translation law almost surely when $k>0$. For the same uniform cube, the optimal order limit holds almost surely too. | Paper |
| [Theorem 11.2](paper/extensions.tex#L30) | If both laws on a common support give ball probabilities between $ar^s$ and $br^s$ uniformly at small radii, the data-independent mean is $\Theta(n^2/\log n)$ and all orders cost $\Omega(n^2/\log n)$ with high probability. | Paper |

## Scan and ordering

For a query $x$ let $a_r(x)$ be the first one-based position with $d(x,y)<r$, or the list length if there is no such position. A row minimum equal to $r$ gives a miss.

| Library | Statements and hypotheses |
| --- | --- |
| [Scan](../Hausdorff/Scan.lean) | `row_spec` and `scan_spec` characterize the output by upper cuts. For initial $h$ the output is at most $r$ precisely when $h\le r$ and each query has a target at distance at most $r$ or the sentinel is at most $r$. `row_short` detects a hit in a short prefix. `scan_bound` sums row lower bounds. `row_le` and `scan_le` give the full-scan upper bounds. |
| [Order](../Hausdorff/Order.lean) | `row_first` and `first_anti` identify work and its monotonicity. `locked` sums the costs at a covering threshold below or at the sentinel. `oracle_lower` bounds every order from below by $\sum_x a_r(x)$ whenever $r$ covers the queries. `oracle_attain` and `maximizing_first` give equality and optimality for a first row with minimum $r\le\mathrm{cap}$. |
| [Line](../Hausdorff/Line.lean) | `matching` applies when matched distances are at most $r$ and only a match can lie strictly below $r$. Each row must reach its matched target. `rankSum` sums those ranks. For $M=2n+1$, $X_i=Mi$, $Y_i=Mi+i+1$, `self_line` and `separated` identify the matches, `line_tie_free` proves uniqueness of each cross-distance, and `line_lower` gives $2T\ge n(n+1)$. |
| [Line orders](../Hausdorff/Order.lean) | `line_attain` uses $n=m+1$, sentinel at least $n$, query $m$ followed by $0,\ldots,m-1$ and increasing targets. `tied_full` uses $X_i=4i$ and $Y_i=4i+1$ for arbitrary permutations and sentinel. |

For the permutation mean, equation (1) uses the number $b_i$ of strict hits in row $i$ at $H_{i-1}$. For a fixed query order and a uniform target permutation the probability of surviving $j<n$ tests is $\binom{n-b_i}{j}/\binom nj$. The expected cost is $n$ for $b_i=0$ and $(n+1)/(b_i+1)$ otherwise. For distinct row minima and an independently uniform query permutation the expected number of records is $L_n$. The proof of Theorem 9.1 combines those facts. The [integer enumeration](../experiments/independent.py) checks small instances of this argument.

## Finite cell bound

Take $q,t>0$, $n=qt$, $4q\le 2^t$, $32jK\le q$ and $j\le n$. The last inequality follows for positive $K$ as in Theorem 9.2. `Realizes` permits a different distance matrix, sentinel, radius $r$, decoration and ordering for every word pair. Same-label pairs have distance at most $r$. For each target the query labels at distances strictly below $r$ fit into a list of length at most $K$.

Let $Q=\sum_i N_i^2$ for query occupancies $N_i$ and let $Z$ count missing target labels. The proof of equation (11) gives

$$
nju\le uT_n+jQ+ju(jKu)+njuZ.
$$

| Library | Step |
| --- | --- |
| [Sum](../Hausdorff/Sum.lean) | The function `tot` sums over positions. `tperm`, `tflat` and `tswap` allow reordering and expansion with multiplicities. |
| [Cells](../Hausdorff/Cells.lean) | `light` bounds the mass of low-occupancy cells. `grid_order` uses the first $j$ targets and the collision charge when query labels have matching targets. |
| [Sampling](../Hausdorff/Sampling.lean) | `mem_words`, `words_nodup` and `word_size` identify the uniform sample space. `collision_total` gives $\mathbb E Q=n+n(n-1)/q$. `missing_total` gives $\mathbb E Z=q(1-1/q)^n$. |
| [Average](../Hausdorff/Average.lean) | `charge` covers missing labels too. For $u=8t$, `few_collisions`, `few_holes` and the size hypotheses bound each extra term in expectation by $nju/4$. `average_lower` sums over the product space. |
| [Square](../Hausdorff/Square.lean) | `grid_injective` identifies valid tuples with their coordinates. `same_cell`, `near_axis` and `nearby` give `square_realizes` with squared radius $2R^2$ and $K=25$. `scale` and `square_lower` specialize the parameters. `lattice_ok` and `lattice_lower` use $R=1$. |
| [Distinct](../Hausdorff/Distinct.lean) | `sprinkle_labels` and `sprinkle_ok` preserve the words in cells of side $n+2$. `sprinkle_distinct` and `sprinkle_disjoint` use reverse positions and cloud tags. `distinct_lower` allows both permutations to depend on the full pair of words. |

For $L=40\cdot 2^k$, $q=L^2$, $t=13+2k$ and $j=2\cdot4^k$, the square inequality reads

$$
n^2(q^n)^2\le 3200t\sum_{x,y}T(x,y).
$$

Dividing by $(q^n)^2$ gives the mean bound. The lattice points are iid with replacement. In the disjoint example the labels are iid and the offsets depend on position. Since $t$ grows logarithmically in $n$, this sequence rules out a uniform $O(n^{2-\epsilon})$ bound for any fixed $\epsilon>0$. This asymptotic inference and conditioning continuous samples on the grid are mathematical steps outside Lean.

### Supporting lemmas

| Module | Role in the proof |
| --- | --- |
| [Order](../Hausdorff/Order.lean) | `first_full` charges the entire list when there is no strict hit. For $h\le r\le\mathrm{cap}$ and a row minimum at most $r$, `row_lock` gives output $r$ when the incoming threshold or the minimum equals $r$. |
| [Line](../Hausdorff/Line.lean) | `pos_row` bounds the work below by the rank of the only possible strict witness at a covering threshold. |
| [Sum](../Hausdorff/Sum.lean) | `tn` and `tc` expand sums by list constructors. `tconst`, `tadd` and `tmul` give linearity. `tmono`, `teq` and `tone` compare sums and individual terms. `tmap` and `tapp` handle mapped and concatenated lists. |
| [Label counts](../Hausdorff/Sum.lean) | `tcount` evaluates an indicator sum. `count_range` counts each valid label once in the alphabet. `countTotal` recovers a word's length by summing its label counts. |
| [Sampling](../Hausdorff/Sampling.lean) | `word_step` expands a sum by the first letter. `word_ok` gives length and alphabet bounds. `absent_add` sums absence over all possible new letters. Prepending $x$ increases the collision count by $1+2N_x$ by `add_collision`. `collision_perm` preserves that count under reordering. |
| [Average](../Hausdorff/Average.lean) | `twice` gives $2(q-1)^q\le q^q$ for $q>0$, which bounds the probability of a missing label. |
| [Distinct](../Hausdorff/Distinct.lean) | `sprinkle_tag` bounds the reverse index and identifies the cloud tag. `sprinkle_valid` verifies the cell and offset ranges. |

## Translation law

In [§4](paper/main.tex#L121) each cloud is an iid sample, the clouds are independent, and the orders are independent of the coordinates. Write queries as $X=(s,u)$ and targets as $Y=(a+t,v)$ with densities $f(s,u)$ and $g(t,v)$ in local coordinates on the unit cube. The $\ell$ shifted coordinates have positive translation vector $a$ after reflection. The remaining $k=d-\ell$ coordinates span the farthest face. For $k>0$ write $\alpha=\ell+k/2$, $D=\lVert a\rVert$ and $w=a/D$ when $\ell>0$. For zero translation use empty products and $K=\omega_d$. Otherwise $K=(2\pi D)^{k/2}/(\Gamma(1+\alpha)\prod_i w_i)$. Set

$$
J=\frac{\Gamma(k/2)}{\Gamma(\alpha)\prod_i w_i},\qquad
C=\max_{F}\frac{2^{k-\dim F}\dim F}{2\alpha\min_{u\in F}g(0,u)},\qquad
\delta_n=\left(\frac{C\log n}{Kn}\right)^{1/\alpha}.
$$

$F$ ranges over closed faces including the whole tangential cube. The radius is $\sqrt\delta$ on coincident supports and $D+\delta$ for a nonzero translation. The leading work for continuous positive densities $f,g$ on their respective cubes is

$$
\begin{cases}
\displaystyle \frac{nJ}{K}\delta_n^{-k/2}\int_{[0,1]^k}\frac{f(0,u)}{g(0,u)}\,du,& k>0,\\[6pt]
\displaystyle (1+f(0)/g(0))n\log n,&k=0.
\end{cases}
$$

The ratio of work to this expression tends to one in $L^1$. In §6 the long-prefix estimate and the fixed-radius bounds control the adaptive scan. In §7 the corner case separates the cost of record rows from the waits on later rows. For uniform squares with a shift of length $D$ on one axis the coefficient of $n^{4/3}/(\log n)^{1/3}$ is $2(3/K^2)^{1/3}$ with $K=4\sqrt{2D}/3$. The fraction of pairs below $D$ stays positive.

## Fluctuations and optimal orders

- [Section 8](paper/fluctuations.tex) uses the running greatest height $M(t)$ of Poisson points on $(0,1]\times\mathbb R$ with intensity $dt\,e^{-x}dx$. Equations (7)–(10) control uncovered area and the integrated clipped maxima. The work has mean $n^2/\log n+(1-\gamma_{\rm E}+o(1))n^2/\log^2 n$ and standard deviation asymptotic to $n^2/\log^2 n$.
- [Section 10](paper/optimal.tex) defines $\gamma_d$ by the infimum of $\omega_d V^{-2}\int_Q(a(x)-1/2)\,dx$ over finite ordered unit-ball covers of cubes of volume $V$, with centers in the cube. Here $a(x)$ is the first covering index. The bounds are $\gamma_1=1/2$, $1/2<\gamma_d<1$ for $d\ge 2$, and $5\pi/(18\sqrt3)\le\gamma_2<0.529$.
- [Section 10.4](paper/optimal.tex#L90) allows $b$ common lists and $h$ maximizing rows. Interleaving and splitting prove $T_n^*/b\le T_{n,b}^*\le T_n^*/b+(h+1)n$. For independent uniform samples from the same cube with a unique maximizer and $b=o(n/\log n)$, the leading optimum divides by $b$. In that model the threshold for linear work is of order $n/\log n$ lists.
- [Section 11](paper/extensions.tex) uses rectangular comparisons between geometric subsequences for optimal orders. The regular-support result includes bounded densities bounded away from zero on compact smooth manifolds.

[Experiments and data](../experiments/README.md) · [Prior work](prior-work.md)
