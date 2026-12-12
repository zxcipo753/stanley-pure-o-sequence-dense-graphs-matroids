# Pure O-sequences for dense graphs and dense restrictions of projective geometries

**Peiwei Wu and Qian Peng**  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) | [LaTeX source](main.tex) | [Finite verification](verify_stanley_dense_graphs_matroids.py)

## Results

Stanley's conjecture asks whether the independence h-vector of a matroid
counts the monomials in a finite order ideal whose maximal members all have
the same degree. The paper separates existence of such an ideal from the
stronger requirement that its coordinate faces model restrictions to a
chosen basis and independent subsets of the remaining elements.

- **Theorem A.** For every fixed positive $\gamma$, all sufficiently large
  simple graphs on $n$ vertices with minimum degree at least $\gamma n$
  satisfy Stanley's conjecture. Disconnected graphs and graphs with small
  edge cuts are included.
- **Corollary.** This holds with probability tending to one for $G(n,p)$ at
  fixed $0<p<1$ and for $G(n,m)$ with $m/\binom n2\to p$. In particular,
  a fraction $1-o(1)$ of labelled simple graphs satisfy the conjecture.
- **Theorem A'.** For fixed prime power $q$ and fixed $\epsilon>0$, a
  simple rank-$r$ matroid over $\mathbb F_q$ with at least $\epsilon q^r$
  elements satisfies the conjecture for all sufficiently large $r$.
- **Theorem B.** In both graph models, with probability tending to one,
  every spanning tree has a forest of at most eight chords whose subsets
  preclude the pure coordinate faces required by Klee and Samper. Thus
  every spanning tree fails to carry an Oh fibre system.
- **Theorem C.** For a specified basis, the componentwise minima of rank,
  corank and size for this failure are $(6,4,10)$ for both graphic and
  regular matroids and $(5,3,8)$ for binary matroids. The graphic example
  is planar. The paper gives unrestricted pure ideals for both examples.

Part I constructs a colex order ideal from first differences up to a bounded
distance from the top. A deterministic modular colouring covers the remaining
colex prefixes even when the final coefficient drops. Part II recovers the
fibres from face purity.
It then combines three local obstructions with properties of the random
host that hold simultaneously for all spanning trees.

## Build

Run from the repository root with Tectonic. The bibliography and the
figure are included in the source.

```sh
tectonic main.tex
```

## Verification

The standalone verifier uses Python 3.8 or later and the standard library.
Both modes use exact integers and rational numbers. All checks remain
active under optimization.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_stanley_dense_graphs_matroids.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_stanley_dense_graphs_matroids.py
```

To compare the complete outputs in a POSIX shell, run

```sh
logdir=$(mktemp -d)
OMP_NUM_THREADS=1 python3 -W error -I -B verify_stanley_dense_graphs_matroids.py > "$logdir/regular"
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_stanley_dense_graphs_matroids.py > "$logdir/optimized"
cmp "$logdir/regular" "$logdir/optimized"
cat "$logdir/regular"
```

The first line is `AST 0 0 0 0`. The four counts refer to assertions,
floating-point or complex literals, explicit float or complex constructors,
and true division. Six `REJECT` lines confirm that each corrupted input
failed for its intended reason. The last line is `PASS`.

The four-row census tests all 3,003 five-column multisets. Of these, 1,215
have rank four and 892 also pass the triple test. The program verifies the
full distribution, the bound for each group of indispensable columns,
the obstruction masks, the two unrestricted ideals and 27 choices of
tripod arm lengths.

The program checks forest identities on all 1,024 labelled graphs on five
vertices. In each of the 728 connected hosts it enumerates all spanning
trees and compares the resulting 0-to-1 path distribution with the
determinant formula in §6, a product of ratios of principal minors of the
graph Laplacian.

Other checks include finite colex comparisons, three explicit greedy
coverings, odd sums on 142 point sets and 12 affine and projective profiles.
The manuscript proves the general covering lemma, the asymptotic estimates
and the simultaneous statement over all spanning trees.

## Citation and license

[Citation metadata](CITATION.cff) records the authors and release details.
The work is distributed under the [MIT License](LICENSE).
