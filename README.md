# uniform-small-points
Uniform bounds for points of small canonical height on ℙ¹ via the higher abc inequality, with applications to the Morton–Silverman uniform boundedness conjecture and Silverman’s dynamical Lang conjecture.

## Main theorem

**Theorem 1.1.** Assume the bounded-degree higher $abc$ inequality stated in Section 2 of the paper.
For integers $d \ge 2$ and $D \ge 1$, there exist a real number $\delta = \delta(d,D) > 0$
and an integer $M = M(d,D) \ge 1$ such that for every number field $K$ with
$[K:\mathbb{Q}] \le D$ and every rational map $f \in K(z)$ of degree $d$,

```math
\left\lvert \left\lbrace x \in \mathbb{P}^1(K) \mid
\widehat{h}_f(x) \le \delta \mathcal{H}_K(f)
\right\rbrace \right\rvert \le M.
```

Here $\widehat{h}_f$ is the canonical height associated to $f$, and

```math
\mathcal{H}_K(f) = 1 + \min_{\gamma \in \mathrm{PGL}_2(K)}
h(\gamma \circ f \circ \gamma^{-1}),
```

where $h(g)$ is the absolute logarithmic projective height of the joint
coefficient vector of a coprime homogeneous lift of $g$.

## License

This work is licensed under the
[Creative Commons Attribution 4.0 International License (CC BY 4.0)](
https://creativecommons.org/licenses/by/4.0/).

Copyright © 2026 Yutong Zhang and Yaoran Yang.

You are free to share and adapt this work for any purpose,
including commercial use, provided that appropriate credit
is given, a link to the license is provided, and changes
are indicated.
