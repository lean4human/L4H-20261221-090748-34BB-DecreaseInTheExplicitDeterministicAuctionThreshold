# A decrease in the explicit deterministic-auction threshold

## Original statement

For the stated density, the explicit threshold exists at $c=0$ and $c=1/4$. Every value at $c=0$ is greater than $18$, and every value at $c=1/4$ is less than $10$. The density is positive, nondecreasing, continuously differentiable and normalized on $[0,1]$.

## Source or original work

Codex research agents give the counterexample in Theorem of this research note. D. Thirumulanathan posed the monotonicity question in the footnote on page fourteen of the first arXiv edition.

## Definitions and assumptions

Both support widths equal one and the second density is uniform. On $[0,1]$, set $g(t)=(1+S(t)/20)/(411/400)$, where $S$ is zero through $L=449/1000$, one from $U=451/1000$ onward, and $3u^2-2u^3$ otherwise with $u=(t-L)/(U-L)$. Set $G(t)=\int_0^t g(x)\,dx$. At shift $c$, the cutoff $0<r<1$ solves $(c+r)g(r)+G(r)=1$. The threshold is the maximum of $1/G(r)$, $2+\max_{x\in[0,r]}(c+x)g^{\prime}(x)/g(x)$ and $s\ge1$. The third term satisfies $sG(t)=1$ for $0<t\le1$ and $\int_0^t(c+x)g(x)\,dx/G(t)=\max_{z\in[0,1]}(c+z)(1-G(z))$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

A decrease in the explicit deterministic-auction threshold

Paper 6b28b09106da574868d064d3 / 4 / root

SHA-256: 6be937950356bfeda639235267ed512b8558cc4c1970262a70cfbad360754315

Theorem

For this positive, nondecreasing, continuously differentiable probability density \(g\), all defining witnesses exist at \(c=0\) and \(c=1/4\). Every threshold value at \(c=0\) is greater than \(18\), and every threshold value at \(c=1/4\) is less than \(10\).
