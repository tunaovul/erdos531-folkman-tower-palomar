# A tower bound for Folkman numbers (Erdős #531) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of an
upper bound on Folkman numbers, for [Erdős problem #531](https://www.erdosproblems.com/531).
The Folkman number $F(k)$ is the least $N$ such that every 2-colouring of $\{1, \dots, N\}$
contains a set of $k$ distinct positive integers whose nonempty subset sums are all at most $N$
and all of one colour. The entry proves

$$F(k) \le \mathrm{tw}_{2k-2}(2k+2) \qquad (k \ge 2),$$

a tower of $2k - 2$ twos topped by $2k + 2$. The only upper bound for $F(k)$ we found stated in
the literature is A. D. Taylor's of 1981, a stack of $4k - 3$ threes, and the bound here is smaller.
It is probably not the best that published methods give: a 2020 argument of T. Sanders seems to
yield more for $k \ge 5$ (see [below](#what-is-known-and-what-is-new-here)). The value of this
entry is an elementary proof, checked in Lean. It has not been checked by a human expert, and every
ingredient of the proof is published. The problem itself (is $F(k)$ double exponential, or does
it grow like a tower?) remains open, and this entry does not answer it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

`Challenge.lean` imports Mathlib only:

```lean
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

def tw (h x : ℕ) : ℕ := (fun y => 2 ^ y)^[h] x

theorem Erdos531FolkmanTower.erdos_531_tower_bound (k : ℕ) (hk : 2 ≤ k) :
    Forces k (tw (2 * k - 2) (2 * k + 2))
```

`SubsetSumsMonochromatic` and `Forces` are copied verbatim from the open formal-conjectures pull
request [#8743](https://github.com/google-deepmind/formal-conjectures/pull/8743) by liuhua3251
(head commit `f87a6256f9f9506ac851503c2c37daae326514de`, file
`FormalConjectures/ErdosProblems/531.lean`), moved into the namespace `Erdos531FolkmanTower`.
`tw h x` is a tower of `h` twos topped by `x`.

- **Why `Forces` and not `F k ≤ …`.** The pull request defines `F k = sInf {N | Forces k N}`.
  In Lean, `sInf` of an empty set of natural numbers is `0`, so `F k ≤ X` alone would hold
  trivially if no `N` worked, and would be weaker. `Forces k X` says directly that $X$ works and
  implies `F k ≤ X` (`Erdos531FolkmanTower.F_le` in `Erdos531FolkmanTower/Proof.lean`).
- Only the colours of $1, \dots, N$ matter, because every nonempty subset sum is positive and at
  most the total.
- `2 * k - 2` is natural subtraction, harmless for $k \ge 2$. The cases $k = 0, 1$ are excluded.
- For $k = 2$ the bound is $2^{64}$, while $F(2) = 9$. Only the height of the tower matters.

## Layout

- `Challenge.lean`: the definitions and the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos531FolkmanTower.proof`.
- `Erdos531FolkmanTower/Statement.lean`: the definitions and `Erdos531FolkmanTower.statement`.
- `Erdos531FolkmanTower/Proof.lean`: assembly, and the corollary `F_le`.
- `Erdos531FolkmanTower/Cfg.lean`, `Dich.lean`, `Box.lean`, `QStep.lean`, `Top.lean`,
  `Tower.lean`: the proof development (about 1,000 lines in all).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

The proof follows the off-diagonal induction of Frederickson and Yepremyan (2025, Theorem 5.1),
which they use for colourings of projective spaces over $\mathbb F_2$ and $\mathbb F_3$: build
only one colour; if it is sparse, find the other colour directly; otherwise find a dense cube and
recurse inside its generators. Red is `true`, blue is `false`.

1. **Configurations** (`Cfg.lean`). `Q a b n`: for every 2-colouring of the finite subsets of
   ℕ there are $a$ pairwise disjoint nonempty subsets of $\{0, \dots, n-1\}$ all of whose
   nonempty unions are red, or $b$ such sets all of whose nonempty unions are blue. `Q_base`:
   `Q 1 b b`.
2. **Greedy dichotomy** (`Dich.lean`). Choose $b$ positions in $\{0, \dots, L-1\}$ one at a
   time. Either every nonempty combination of the chosen positions is blue, or at some step a
   single slice is dense: at least $L/2^{b-1}$ values of the next position make some combination
   red.
3. **Density box lemma** (`Box.lean`). On a mixed-radix grid of size
   $W(D, e) = 2^{(e+1)(2^D - 1)}$, a relation that holds on at least a $2^{-e}$ fraction of the
   points holds on a whole $D$-dimensional box $u + \sum_{c \in J} s_c$ with superincreasing
   steps $s_c$. Each dimension costs one pair-counting step (`kst`).
4. **Recursion step** (`QStep.lean`). `Q a b d → Q (a+1) b n` with
   $n = (b + (d + W(d, b-1) + 1)^2)^2$. Grid points are read as sets (an anchor plus initial
   segments of $d$ chains, one block per position), so a box is a red Boolean-algebra cube: a
   base $B$ and disjoint generators $E_c$ with every $B \cup \bigcup_{c \in J} E_c$ red. The
   induction hypothesis applied to $J \mapsto \chi(\bigcup_{c \in J} E_c)$ gives a blue
   $b$-configuration, or a red $a$-configuration that together with $B$ is a red
   $(a+1)$-configuration.
5. **Last step in the integers** (`Top.lean`). The same dichotomy on the $k$ digits of numbers
   $\sum_i (p_i + 1)\,\Omega^i$ in base $\Omega = W(d+1, k-1) + 1$, with the box lemma in one
   digit, gives $k$ blue integers or $k$ red integers: $k - 1$ red ones from `Q (k-1) k d`
   applied to the first $d$ steps of the box, and the base of the face where the last, largest step
   is fixed. The largest step exceeds the sum of the others, so the integers are distinct.
   Their total is at most $(W(d+1, k-1) + 1)^k$. Doing this step in the
   integers, rather than encoding sets as binary numbers, saves one exponential.
6. **Arithmetic** (`Tower.lean`, `Proof.lean`). Each step costs two exponentials, so $k - 2$
   recursion steps from `Q 1 k k` and the last step give $F(k) \le \mathrm{tw}_{2k-2}(2k+2)$.

This repository is a port of
[erdos531-folkman-tower-lean](https://github.com/tunaovul/erdos531-folkman-tower-lean) (Lean
v4.33.1, Mathlib v4.33.1) to Lean v4.35.0, Mathlib `v4.35.0` and the module system. The
mathematical argument is unchanged. The changes are:

- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`.
- `if_pos` and `if_neg`, deprecated in Lean v4.35.0, are replaced in `QStep.lean` and
  `Top.lean` by `ite_eq_left` and `ite_eq_right`, which have the same statements. The text of
  the proof is otherwise unchanged, and it builds on Mathlib `v4.35.0` without further edits.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## What is known, and what is new here

- A. D. Taylor, *Bounds for the disjoint unions theorem* (J. Combin. Theory Ser. A 1981),
  Corollary 3.4: $F(k)$ is at most a stack of $4k - 3$ threes. Theorem 3.1 there bounds the
  $r$-colour disjoint unions theorem with $t$ sets by a stack of height $2r(t - 1)$.
- T. Sanders, *Bootstrapping partition regularity of linear systems* (Proc. Edinb. Math. Soc.
  2020, [arXiv:1904.07581](https://arxiv.org/abs/1904.07581)), proves a bound
  $\exp\exp(r^{O(1)})$ for $r$ colours and any fixed partition regular system, Folkman's
  included. He does not state how the constant depends on $k$. By our own unrefereed reading,
  tracking it through his proof should give $F(k)$ at most a tower of bounded height, about five
  exponentials. For $k \ge 5$ that would be smaller than the bound here. We learned on 2026-12-21 that
  experts already knew that his paper gives a tower of bounded height, and that stronger bounds are
  known without a written source we could cite.
- Lower bounds: Erdős and Spencer (1989), $F(k) \ge 2^{ck^2/\log k}$; Balogh, Eberhard,
  Narayanan, Treglown and Wagner ([arXiv:1703.02473](https://arxiv.org/abs/1703.02473), 2017),
  $F(k) \ge 2^{2^{k-1}/k}$.
- A tower of height $4k - 3$ with entries at least 2 is at least $\mathrm{tw}_{4k-3}(1)$, and
  $\mathrm{tw}_{2k-2}(2k+2) < \mathrm{tw}_{4k-3}(1)$ for every $k \ge 2$. So
  the bound here is smaller than Taylor's for every $k \ge 2$.

A literature search on 2026-12-16 (arXiv, OpenAlex, Semantic Scholar, MathOverflow, zbMATH,
GitHub code, repositories and issues, erdosproblems.com, and the works citing Taylor 1981,
Johnston–Lu–Milans 2015, Gunderson–Rödl–Sidorenko 1999, Balogh et al. 2017 and
Frederickson–Yepremyan 2025) found no stated improvement of Taylor's upper bound. We noticed
what Sanders' proof seems to give only on 2026-12-18. Every ingredient of the proof here is
published: the off-diagonal induction of Frederickson and Yepremyan, and density lemmas for
Boolean-algebra and Hilbert cubes (Johnston–Lu–Milans 2015, Gunderson–Rödl–Sidorenko 1999,
Szemerédi 1969, Gunderson–Rödl 1998). An expert may well consider the combination routine.
Earlier references and corrections are welcome.

## Provenance and AI use

A literature check of #531 found the upper bound unchanged since 1981 and set "a tower of smaller
height" as a target. An AI agent (Claude Fable 5.2), without web access, found an informal proof
(a Lubell-mass version of the Johnston–Lu–Milans lemma inside the Frederickson–Yepremyan
induction). A separate AI session refereed it and judged it correct, and a third ran the novelty
search. An AI agent (Claude Fable 5.2) then wrote the Lean proof in about 45 minutes, given only
the locked statement, with the informal proof removed from its workspace, and found its own
route (the greedy dichotomy and grid box lemma above). Claude Opus 5.5 made this port. All agents
ran in Claude Code, inside a research harness with a locked statement, kernel-checked
verification and standard axioms only. No human wrote the mathematics or the Lean proof. The
human maintainer chose the problem and approved the formal statement before any proving. See
`formalization.yaml` for details.

## References

- J. Balogh, S. Eberhard, B. Narayanan, A. Treglown, A. Z. Wagner, *An improved lower bound for
  Folkman's theorem*, Bull. Lond. Math. Soc. 49 (2017) 745–747. arXiv:1703.02473.
- J. Balogh, M. Lavrov, G. Shakan, A. Z. Wagner, *Monochromatic Hilbert cubes and arithmetic
  progressions*, Electron. J. Combin. 26(2) (2019). arXiv:1805.08938.
- P. Erdős, J. Spencer, *Monochromatic sumsets*, J. Combin. Theory Ser. A 50 (1989) 162–163.
- B. Frederickson, L. Yepremyan, *Vector space Ramsey numbers and weakly Sidorenko affine
  configurations*, Q. J. Math. 76 (2025) 77–94. arXiv:2308.13489.
- D. S. Gunderson, V. Rödl, *Extremal problems for affine cubes of integers*, Combin. Probab.
  Comput. 7 (1998) 65–79.
- D. S. Gunderson, V. Rödl, A. Sidorenko, *Extremal problems for sets forming Boolean algebras
  and complete partite hypergraphs*, J. Combin. Theory Ser. A 88 (1999) 342–367.
- T. Johnston, L. Lu, K. G. Milans, *Boolean algebras and Lubell functions*, J. Combin. Theory
  Ser. A 136 (2015) 174–183. arXiv:1307.3312.
- E. Szemerédi, *On sets of integers containing no four elements in arithmetic progression*, Acta
  Math. Acad. Sci. Hungar. 20 (1969) 89–104.
- A. D. Taylor, *Bounds for the disjoint unions theorem*, J. Combin. Theory Ser. A 30 (1981)
  339–344.
- [Erdős problem #531](https://www.erdosproblems.com/531)

## Licence

Apache-2.0 (`LICENSE`). The definitions `SubsetSumsMonochromatic`, `Forces` and `F` are copied
from formal-conjectures pull request #8743 (Apache-2.0, copyright The Formal Conjectures Authors).
