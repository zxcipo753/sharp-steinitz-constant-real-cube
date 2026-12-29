# The Steinitz Constant of the Real Cube Has Order √d

Qian Peng ([corresponding author](mailto:qianpeng@student.unimelb.edu.au)) and Peiwei Wu

December 24, 2026; expanded December 25, 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Lean 4 proofs](#verification-and-use)

[Archive and companion files](https://doi.org/10.5281/zenodo.25579107) · [Earlier paper on the dimension bound](https://doi.org/10.5281/zenodo.25580527)

## Uniform tracking and the cube constant

Theorem 1 assigns distinct times in $(0,1)$ to any finite indexed family of real vectors $v_j\in[-1,1]^d$, including repeated vectors. A single choice satisfies

$$
\sup_{0\le t\le1}\left\|\sum_{j=1}^n(\mathbf{1}_{t_j\le t}-t)v_j\right\|_\infty\le C\sqrt d
$$

with an absolute constant. For zero total, sorting the times gives one order with all partial sums bounded by $C\sqrt d$. A deleted-row Hadamard family of length $2^{\lfloor\log_2(d+1)\rfloor}$ witnesses the lower bound for the supremum over lengths. Thus $S(\ell_\infty^d)=\Theta(\sqrt d)$ (Corollary 2).

The proof combines all subdivisions in one finite game. The decrease of a potential along nested subspaces pays for successive corrections. This removes the factor $\log^{3/2}(ed)$ in the [earlier Peng–Wu bound](https://doi.org/10.5281/zenodo.25534641).

## One order for all lengths

For $0<s\le d$, set $F_d(s)=\min\{s,\sqrt{s\log(ed/s)}\}$ and $F_d(0)=0$. For any $n\ge1$ vectors with mean $\bar v$, Theorem 10 gives one permutation $\pi$ such that every cyclic interval $I$ of $k$ positions satisfies

$$
\left\|\sum_{i\in I}(v_{\pi(i)}-\bar v)\right\|_\infty
\le C F_d(\min\{k,n-k,d\}).
$$

For any prescribed set $L\subseteq\{1,\ldots,n-1\}$ of at most $e^{\gamma d}$ cardinalities, one zero-sum family has the following property. For every $k\in L$, every $k$-element subset has sum of maximum norm at least $c F_d(\min\{k,n-k,d\})$. Thus a single family can work for all sizes when $n\le e^{\gamma d}$. For any fixed positive lower constant, simultaneous sharpness at all sizes forces $n\le e^{O(d)}$.

Taking $k=\lfloor n/2\rfloor$ gives the sharp worst-case dependence on dimension and length in the free-order cube part of [Bansal and Nikolov, Problem 3](https://arxiv.org/pdf/2608.00140#page=19). The proof allows reordering after seeing the entire input. Prescribed-order signed prefixes and Euclidean norms are separate problems.

## Subsets with sum in the cube

Let $\tau(d)$ be the least $l$ such that a list of at least two cube vectors whose sum lies in the cube always has a sublist of between $2$ and $l$ terms with sum in the cube. Theorem 11 gives

$$
(c\sqrt d)^d\le\tau(d)\le(C\sqrt d)^d.
$$

Deleting one term of a minimal zero-sum sign list and perturbing toward it gives $\tau(d)\ge D(\{-1,1\}^d)-1$ for the sign-cube Davenport constant. The numerical lower bound uses [Alon and Vũ, Proposition 3.4.3](https://doi.org/10.1006/jcta.1997.2780). Applied to a primitive relation, the same construction gives matching bounds up to exponential factors on the subadditivity test length in Corollary 12. [Han, Corollary 8.1](https://arxiv.org/pdf/2612.39748#page=30) gives strong lower examples even for sign vectors. The proof here uses the perturbation to handle arbitrary minimal sign lists, and uses primitivity to rule out short relations with unrestricted repetitions.

## Verification and use

The companion archive `SharpSteinitz-lean4-e2e-v201.tar.gz` contains Lean 4 proofs of all twelve numbered results. Its `SCOPE.md` matches the paper statements to the declarations. Theorem 10 treats intervals that cross the end of the order and gives the converse for every fixed positive lower constant. For Theorem 11 and Corollary 12, the Walsh construction proves the sign-matrix estimate used from Alon and Vũ, with ratio at least $(\sqrt d/64)^d$ for $d\ge 2$. The subadditivity tests allow repeated summands.

The manuscript and the finite checks run independently of the Lean development.

Run the following commands in this directory with Tectonic and Python 3 installed.

~~~sh
tectonic main.tex
python3 -I -B -W error verify.py
~~~

The Python script uses the standard library. Its 140 finite diagnostic suites include tests of interpolation, coefficient extraction, conditioning, delayed jumps, balanced splitting, cyclic complements, paired multiplicities, simultaneous subset bounds and box tests with repeated summands. The paper lists selected tests and their mathematical scope. Some checks use floating-point tolerances. No general theorem depends on these runs.

The [license](LICENSE) applies CC BY 4.0 to the manuscript and MIT to the code.
