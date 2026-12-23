# The Sharp Square-Root Steinitz Constant for the Real Cube

**Qian Peng** ([ORCID](https://orcid.org/0009-0009-2486-2485), [corresponding author](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu** ([ORCID](https://orcid.org/0009-0008-3096-1669))

December 24, 2026 · [Manuscript](main.pdf) · [LaTeX source](main.tex) · [Citation](CITATION.cff)

## Theorem 1

There is an absolute constant $C$ such that for every integer $d\ge 1$ and every finite family $v_1,\ldots,v_n\in[-1,1]^d$ there are distinct times $t_1,\ldots,t_n\in(0,1)$ satisfying

$$
\sup_{0\le t\le1}
\left\|\sum_{j=1}^n(\mathbf{1}_{t_j\le t}-t)v_j\right\|_\infty
\le C\sqrt d .
$$

For zero total, sorting the times bounds every partial sum. Deleting the constant row of a Sylvester Hadamard matrix gives the matching lower bound, so $S(\ell_\infty^d)=\Theta(\sqrt d)$. The entries are unrestricted real numbers in the cube. The estimate is uniform in length and multiplicities.

The proof assigns times using independently adjustable groups of columns. A single finite game combines the subdivisions, and a potential on nested subspaces bounds their total cost. Only the ranks near group boundaries require a second ordering estimate. This resolves the dimension-only free-order cube part of [Bansal and Nikolov, Problem 3](https://arxiv.org/abs/2608.00140). Prescribed-order signing, Euclidean norms and the optimal dependence on length are separate questions.

The earlier [Peng–Wu preprint](https://doi.org/10.5281/zenodo.25529845) obtained the same dimension exponent with an additional $\log^{3/2}(ed)$ factor.

## Build and checks

Run both commands in this directory with Tectonic and Python 3 installed.

~~~sh
tectonic main.tex
python3 -I -B -W error verify.py
~~~

The proof is analytic. The [standard-library verifier](verify.py) runs 138 finite diagnostic test suites on intermediate algebraic, combinatorial and numerical identities, including coefficient extraction, interpolation, conditional optimization and delayed jumps. The checks do not certify the asymptotic quantifiers. No proof-assistant formalization is claimed.

The [license](LICENSE) applies CC BY 4.0 to the manuscript and MIT to the code.
