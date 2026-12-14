# Minimal Period Dichotomy in Adaptive and Non-Adaptive Integer Linear Information

Daniil Verbitskiy and Mikhail Novozhilov

[Theorem](#theorem) · [Period doubling example](#period-doubling-example) · [Proof sketch](#proof-sketch) · [Reproduction](#reproduction)

![The least static period divides the least adaptive period, which divides twice the least static period.](assets/period-dichotomy-en.png)

## Theorem

An unknown vector belongs to the integer cube $X_R=[-R,R]^n\cap\mathbb{Z}^n$. The goal is to estimate an integer linear form $g(x)$ from exact answers to integer linear queries. Fix a finite, nonempty family of admissible ordered query lists.

| Mode | How queries are chosen | Optimal width |
| --- | --- | --- |
| Static (non-adaptive) | The entire list is chosen before the first answer | $W_s(R)$ |
| Deterministic adaptive | Each query or decision to stop depends on the preceding answers. Every realized list must be admissible | $W_a(R)$ |

A protocol's width is the largest difference in $g(x)$ between two inputs with the same transcript. Minimizing this width over admissible protocols gives the optimal width, which equals twice the minimax absolute error for a real-valued estimate of $g(x)$.

Both widths share a linear term $\lambda R$. For each admissible list $A$, take the maximum of $g(v)$ over $[-1,1]^n\cap\ker A$. The slope $\lambda$ is twice the smallest of these maxima. The deficits $D_i(R)=\lambda R-W_i(R)$ are eventually periodic. Their **least positive eventual periods** satisfy

$$
p_s\mid p_a\mid 2p_s
\qquad\Longleftrightarrow\qquad
p_a=p_s\quad\text{or}\quad p_a=2p_s.
$$

Adaptivity can reduce the width at a given radius while doubling the period of its deviation from linear growth.

## Period doubling example

In the three-dimensional integer cube, take $g(x,y,z)=x$, set $m=2k$, and allow every ordered pair of distinct queries from the following set.

$$
A=x+y,\qquad B=x+z,\qquad C=(m-1)x+2my+(m+1)z.
$$

For every integer $k\ge 1$, the least periods are $p_s=k$ and $p_a=2k$. At radii $R=m\ell+k$ with $\ell\ge 0$, the static width is $2R$ and the adaptive width is $2m\ell$.

![Deficits for k = 2 at radii 0 through 5. At R = 2, the static deficit is 0 and the adaptive deficit is 4. At R = 4, both are 0.](assets/sharpness-k2-en.png)

The plot shows six exact values for $k=2$ from the experiment results. The least periods for the whole family are established by [`Gap.doubling`](lean/formal_proofs/Audit.lean#L792).

## Proof sketch

1. **Common period.** For each admissible list, choose a rational vector in its kernel with sufficient gain in the target value. Clearing denominators gives a common integer radius step $p$. At that step, the two inputs in an indistinguishable pair can be moved apart while preserving their transcript. The deficits stabilize on each residue class modulo $p$ and vanish at multiples of $p$.
2. **Width inequalities.** Adding indistinguishable pairs for a fixed list gives $W_s(r+k)\ge W_s(r)+W_s(k)$. In an adaptive tree, move the two inputs of a pair in opposite directions by the difference of a pair from the radius-$k$ cube that agrees on the queries along their path. This preserves the path and gives $W_a(r+2k)\ge W_a(r)+2W_s(k)$.
3. **Divisibility.** The inequalities and common zeros imply that every eventual adaptive period is also a static period, and twice any eventual static period is an adaptive period. The least positive eventual period divides every eventual period.

## Reproduction

| Material | Location |
| --- | --- |
| Formal theorem for the integer cube | [`Cube.dichotomy`](lean/formal_proofs/Audit.lean#L1015) |
| Exact doubling example in a separate two-query model | [`Gap.doubling`](lean/formal_proofs/Audit.lean#L792) |
| Least periods of two explicit residue functions | [`Residue.lean`](lean/formal_proofs/Residue.lean) |
| Lean 4 setup, build, and axiom audit | [Instructions](lean/README.md) · [Logs](lean/results/) |
| Finite checks in Python | [Instructions](experiments/README.md) · [Results](experiments/results/period-checks.json) |

After installing the dependencies, run the Lean build and Python tests from the repository root.

```bash
(cd lean && lake build)
(cd experiments && .venv/bin/python -m unittest discover -s tests -v)
```

The experiment log records 32 comparisons across dynamic programming, enumeration of compatible pairs, and mixed-integer linear programming (MILP), as well as 64 finite-radius inequality checks. These computations verify specific instances. Lean proves the general result for the integer cube and formalizes the doubling example separately for two distinct queries.
