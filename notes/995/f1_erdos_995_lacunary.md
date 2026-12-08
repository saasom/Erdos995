# Erdős #995 — the sharp universal growth scale

**December 8, 2026.** Write $A_N=S_N/N$, with Lebesgue measure on the circle and natural logarithms. The answer to the displayed little-o question is **no**, even with mean zero, unit $L^2$ norm and a positive infinite limsup. The sharp universal upper bound is
$$
                         |A_N|=o(\sqrt{\log N})\quad\text{a.e.}
$$
For every prescribed positive $b_N=o(\sqrt{\log N})$ there is a mean-zero $f\in L^2$ with $\limsup A_N/b_N=+\infty$ a.e. One may even fix $n_k=2^{2^k}$ before choosing $b_N$. The exceptional null set in the upper bound can depend on the sequence and the function. The lower-bound function can depend on the proposed rate. This quantifier matters because each individual pair satisfies the endpoint little-o. [Quas–Wierdl, Theorems B and 2.3](https://arxiv.org/pdf/math/0409001)

*Scope note relative to the Lean 4 formalization:* The fixed sequence and unit-norm normalization follow from the cited literature and rescaling. The Lean endpoints concern real-valued functions; the formal lower theorem constructs a pair $(n, f)$ for each prescribed real gauge. The indicator-tail argument and centered-count construction below are alternate proofs. `Upper.lean` sums positive excesses, and `Lower.lean` centers the square root of a sum of squared spikes.

## The record and the literature

- The site's open-problem list includes #995. The live thread showed eight comments, zero entries under proof claims and zero proof expositions. Ho announced a counterexample in the comments on April 21, gave the stronger single-log lower bound there, and linked v2 on April 22. The July reply discusses the site's proof-claim feature. The database status and these mathematical results can be checked separately. [Open list](https://www.erdosproblems.com/tags/discrepancy/open) · [Thread](https://www.erdosproblems.com/forum/thread/995) · [Quantitative claim](https://www.erdosproblems.com/forum/thread/995#post-5672)
- **Erdős (1949).** Page 51 assumes period one, zero mean and $\int f^2=1$. Theorem 1 proves an infinite limsup of $A_N$. On p. 52, (6) announces the strengthening $\limsup A_N/(\log\log N)^{1/2-\epsilon}=+\infty$, and (7) gives the universal $A_N=o((\log N)^{1/2+\epsilon})$. The detailed construction on pp. 52–55 proves Theorem 1. Erdős describes (6) as a modification and gives no separate proof of (7) there. His 1964 account, p. 58, (15)–(16), explicitly says the example works for every $\epsilon>0$. The duplicated summation in the site's historical upper bound is a transcription error. [1949 scan, p. 52](https://users.renyi.hu/~p_erdos/1949-09.pdf#page=2) · [1964 scan, p. 58](https://users.renyi.hu/~p_erdos/1964-24.pdf#page=7) · [Problem page](https://www.erdosproblems.com/995)
- **Quas and Wierdl (2004 preprint, published online 2009, in print 2010).** Theorem B(2) gives infinite limsup at any positive scale $M_N=o(N(\log N)^{1/p})$ for an $L^p$ function on an aperiodic probability-preserving system, $p>1$. Its last clause allows iterate times $a_k=2^k$. Take $T(x)=2x\bmod 1$, for which each $\{T^j x=x\}$, $j>0$, is finite. Then $T^{a_k}x=2^{2^k}x\bmod1$. For centering even when $b_N$ is small, apply the theorem with $p=2$ and $M_N=N\max(1,b_N)$. Subtracting the mean changes this normalized sum by a bounded amount. On the positive divergent subsequence, division by $Nb_N$ only increases it. Rescaling then gives unit norm. For larger prescribed gap factors one can use $T(x)=ax\bmod1$ with integer $a\ge q$. Theorem 2.3 gives the upper bound even for families of measure-preserving maps (dyadic weights $t^{-1/2}\in\ell^{2,\infty}$). A direct proof appears below. [Theorems in the authors' paper](https://arxiv.org/pdf/math/0409001) · [Published article](https://doi.org/10.1017/S0143385709000054)
- **Ho (2026).** Theorem 1.2 of v3 (October 23), with $p=2$, explicitly constructs one mean-zero function and one lacunary sequence for which $\limsup A_N/(\log N)^{1/2-\epsilon}=+\infty$ a.e. for every $\epsilon>0$. Taking $\epsilon=1/4$ already makes the limsup at the proposed $\sqrt{\log\log N}$ scale infinite. Remark 6.1 gives an upper bound with an epsilon loss. Section 8 asks about removing the loss. The Quas–Wierdl application above addresses that question for the unrestricted worst-case rate. Ho's Fourier-tail construction (Theorem 1.1, relevant to #996) is a different example. [Ho v3, Theorems 1.1–1.2, §§4, 6, 8](https://arxiv.org/pdf/2604.18535v3)
- **Classical lacunary limit theory.** Gaposhkin's 1966 survey, especially II §4, treats systems of dilated functions. His 1970 paper concerns a CLT under weak dependence. Takahashi's lacunary LIL upper estimate for regular functions and Philipp's 1975 discrepancy LIL give the much smaller scale $\sqrt{N\log\log N}$ for centered bounded-variation tests (use the one-dimensional variation–discrepancy inequality). Berkes's invariance principles, Aistleitner–Berkes's Diophantine CLT, and Fukuyama's discrepancy constants concern more structured observables or arithmetic hypotheses. Aistleitner–Frühwirth–Prochno (online 2024, volume 2025) quantify the difference between the Diophantine hypotheses for the CLT and the LIL. Even for smooth tests a universal *independent-sample LIL constant* would be incorrect. These results give no uniform estimate over the unit ball of $L^2$ at the proposed scale. [Gaposhkin 1966](https://doi.org/10.1070/RM1966v021n06ABEH001196) · [Gaposhkin 1970](https://doi.org/10.1137/1115073) · [Takahashi 1962](https://doi.org/10.3792/pja/1195523464) · [Philipp 1975](https://doi.org/10.4064/aa-26-3-241-251) · [Aistleitner–Frühwirth–Prochno, introduction and references to Takahashi, Philipp, and Berkes](https://doi.org/10.1007/s00440-024-01272-6) · [Aistleitner–Fukuyama](https://arxiv.org/abs/1403.1630)

For any $b_N\to\infty$, replacing $f$ by $f-\int f$ shifts $A_N/b_N$ by $o(1)$. The mean matters for the strong law at scale $N$. For the full sequence $n_k=2^k$, Birkhoff's theorem for the ergodic doubling map gives $A_N\to\int f$ even for $L^1$. The gaps in the **exponents** of $2^{2^k}$ change that conclusion. [Raikov case in Erdős, p. 51](https://users.renyi.hu/~p_erdos/1949-09.pdf#page=1)

## Proof track — the endpoint that survives truncation

Let $X_k=|f(\{n_k x\})|$, $X=|f(x)|$. Positive integer dilation preserves Lebesgue measure, so all these variables have the same distribution. Fix $\eta>0$ and set $u_t=\eta\sqrt t$. If the average of the first $2^t$ variables exceeds $2u_t$, its part above $u_t$ has average exceeding $u_t$. Markov and Tonelli give
$$
 \sum_{t\ge1}\Pr\left(2^{-t}\sum_{0\le k<2^t}X_k>2u_t\right)
 \le \int X\sum_{1\le t<(X/\eta)^2}\frac1{\eta\sqrt t}
 \le 2\eta^{-2}\int X^2.
$$
Borel–Cantelli for a countable sequence $\eta\downarrow0$ gives the dyadic little-o. Between $2^{t-1}$ and $2^t$, the average of absolute values is at most twice the right-endpoint average. This proves the full-sequence bound, including for complex $f$. Plain second-moment Markov would give the divergent harmonic series at this endpoint. Truncating before summing is precisely what recovers it. At the proposed smaller scale, $u_t=\eta\sqrt{\log t}$, the count of relevant indices can grow exponentially in $X^2$. An $L^2$ budget cannot pay for that estimate.

### Why the Fourier or walk maximal argument stops

For mean-zero $f$, $g=\gcd(n_i,n_j)$, Parseval gives
$$
 \langle f(n_i\cdot),f(n_j\cdot)\rangle
 =\sum_{s\ne0}\widehat f(s n_j/g)\,\overline{\widehat f(s n_i/g)} .
$$
For a unit-norm example use $f_R=R^{-1/2}\sum_{a=1}^{R} e^{2\pi i2^a x}$. With $n_k=2^k$ the covariance at lag $h$ is $(1-h/R)_+$. A real normalized cosine sum gives the same formula. For $R\ge2N$, $\|S_N\|_2^2\ge N^2/2$. Thus there cannot be a uniform $O_q(N)$ variance estimate by lacunarity alone. Fixed frequency cutoffs do separate after enough gaps. The cutoff needed to make the $L^2$ tail small can grow arbitrarily fast. Menshov–Rademacher needs orthogonality, and Carleson–Hunt controls partial sums in Fourier-frequency order. Distinct input frequencies can produce the same output frequency at many dilate indices. Reflection after a first crossing uses independent symmetric increments. Shared binary digits can violate that hypothesis. The truncation argument still uses geometric endpoints.

## Counterexample track — two obstructions and a construction

### Erdős's linear Rademacher blocks really do stop at the proposed endpoint

In (8) the active part of $f$ is a sum of Rademacher signs on $u_j<m\le v_j$, each with coefficient $1/\sqrt{A_j(v_j-u_j)}$. The disjoint windows cost precisely $\sum_j1/A_j=1$. Erdős takes runs of powers of two, with exponent starts $(2t-1)v_j$ and doubling run lengths $\ell_t$. When $\ell_t\ll v_j-u_j$, most of the shifted sign window is common to the entire run. Separate trials see fresh digits. The expected maximum of the $T$ subgaussian trials is $O(\sqrt{\log(2T)/A_j})$ by a union bound and tail integration. The run lengths already cost exponentially many terms in $T$, so the gain is on the double-log scale. [Erdős, (8)–(16)](https://users.renyi.hu/~p_erdos/1949-09.pdf#page=2)

**Obstruction for every schedule.** For *every* linear sign series $f=\sum a_i r_i$ with real $\sum a_i^2<\infty$, and *any* sequence of measure-preserving maps, $S_N=o(N\sqrt{\log\log N})$ a.e. To see this, remove a bounded finite head. The tail $g$ has coefficient norm $\sigma$, and $\int e^{s|g|}\le2e^{s^2\sigma^2/2}$ by the product of coshes and passage to the limit. Jensen gives the same bound for the exponential of $s$ times the average of the first $2^t$ absolute tail values. Optimizing $s>0$ gives probability at most $2t^{-c^2/(2\sigma^2)}$ to exceed $c\sqrt{\log t}$. For each rational $c>0$ choose the head so $\sigma<c/\sqrt2$. The probabilities are summable. Interpolation with positive sums, then $c\downarrow0$, proves the assertion. This isolates a structural reason for the loss in the printed construction, regardless of how aggressively one reschedules its blocks.

### Spikes nested at zero

For the suggested $F=\sum c_i1_{[0,\delta_i)}$ with $c_i\ge0$, the exact squared norm is $\sum_{i,j}c_ic_j\min(\delta_i,\delta_j)$, by monotone convergence. The diagonal budget misses the overlap. For $c_i=1,\ \delta_i=i^{-2}$ the diagonal converges while the full norm squared diverges like the harmonic series. After centering, replace the minimum by $\min(\delta_i,\delta_j)-\delta_i\delta_j$ for finite sums.

In fact every nonnegative nonincreasing $F\in L^2[0,1]$ obeys the strong law along every Hadamard lacunary integer sequence. Here is a direct check. Discard the finite prefix before the gap inequality holds and choose $q>1$ with $n_{k+1}\ge qn_k$ on the remaining positive tail. For a given $N$ put $G=\min(F,N)$. The chance of any truncation in the first $N$ terms is at most $N\Pr(F>N)\le\|F\|_2^2/N$. Conditional on $n_j x\bmod1$, the values of $n_i x\bmod1$ for $i<j$ are equidistributed on a translated grid of size $n_j/\gcd(n_i,n_j)$. For a monotone function the grid mean differs from the integral by at most its range divided by the grid size, by upper and lower rectangular sums. Thus the absolute covariance of the two $G$ values is at most
$$
 \min\{\|F\|_2^2,\ N\|F\|_1 q^{-(j-i)}\}.
$$
Summing first over lags gives variance $O_{F,q}(N(1+\log N))$ for the truncated sum. Along $N=\lfloor\rho^t\rfloor,\ \rho>1$, Chebyshev for the centered average and the truncation probabilities are both summable, and $\int G\to\int F$. Positivity sandwiches intervening averages between limits $\rho^{-1}\int F$ and $\rho\int F$. Take countably many $\rho\downarrow1$. This excludes a genuine $L^2$ positive nested spike train even at the linear divergence scale. The successful construction below distributes the spikes across digit positions.

### A direct dyadic construction for any strictly smaller gauge

Here is a specialization of Ho's repeated-spike mechanism, choosing the schedule for a **prescribed** $b_N=o(\sqrt{\log N})$. It supplies a proof on the circle independently of ergodic transference. Quas–Wierdl additionally give a fixed sequence valid for every such gauge with a suitable choice of function. [Ho, §§3–4, 6](https://arxiv.org/pdf/2604.18535v3) · [Quas–Wierdl, Theorem B](https://arxiv.org/pdf/math/0409001)

Start with a single dilate $2$. At stage $s\ge1$ let $P$ be the total number already selected and set $\lambda=4^{-s}$ (any comparable choice with summable square roots suffices). Make $T$ trials of lengths $P,2P,\ldots,2^{T-1}P$. Each length equals the full prefix preceding that trial. The last endpoint is $P2^T$. Put $L=2^T P$, twice the longest length. Choose a dyadic probability $p=2^{-d}$ so that
$$
             s^2/(2T)< Lp\le s^2/T,\qquad T\ge 2s^2 .
$$
Rounding the base-two logarithm upward achieves this. The height $H=\sqrt{\lambda/(Lp(1-p))}$ is at least $\sqrt{\lambda T}/s$. If $B(K)=\max(1,\max_{n\le K} b_n)$, then $B(P2^T)=o(\sqrt T)$ for fixed $P$, by splitting off finitely many initial $n$. We can therefore choose $T$ large enough that
$$
                         H\ge 4s B(P2^T).
$$
All choices depend only on the gauge and earlier stages.

Let $I_j(x)$ indicate that the $d$ binary digits after position $j$ are zero. Define
$$
                  F_s(x)=H\sum_{i=0}^{L-1}(I_{U+id}(x)-p).
$$
Choose $U$ beyond earlier function blocks. Disjoint words are independent, so $\int F_s=0,\ \|F_s\|_2^2=\lambda$ and blocks at distinct stages are orthogonal. Moreover $F_s\ge-HLp$, and $HLp=\sqrt{\lambda Lp/(1-p)}\le\sqrt{2\lambda}$. Write $C=\sum_s H_sL_sp_s<\infty$. The sum of the nonnegative uncentered blocks has integral $C$, hence is finite a.e. Subtracting $C$ gives $f=\sum F_s$ a.e. and in $L^2$ (orthogonality), with $\|f\|_2^2=\sum_s4^{-s}$. All countably many selected dilates avoid its exceptional set a.e.

In a trial of length $\ell$ choose exponents $m=M+rd,\ 0\le r<\ell$, and select $n=2^m$. A term $I_{U+(i+r)d+M}(x)$ then occurs for every $r$ when $\ell-1\le i+r\le L-1$. There are $L-\ell+1\ge L/2$ such common words, each repeated $\ell$ times. Choose each $M$ past all earlier exponents and sufficiently large that these words use fresh digits relative to all prior trial events. This is possible after $L,d,U$ are fixed and costs no terms in the prefix. The dilates have ratio at least two. The probability of no common hit anywhere in the stage is at most
$$
                    (1-p)^{TL/2}\le e^{-TLp/2}\le e^{-s^2/4}.
$$
These failure probabilities are summable. On a hit each of the $\ell$ new terms is at least $H-C$, and each preceding term is at least $-C$. Thus at the endpoint $N=2\ell$, $A_N\ge H/2-C$. For all large $s$ this is at least $sB(P2^T)$, hence at least $s b_N$. Almost surely every sufficiently large stage succeeds, proving the claimed positive infinite limsup. The same finite-energy block buys many independent chances of a hit. The energy is paid once, while the number of terms grows geometrically with the number of chances. This accounts for the single logarithm in the sharp rate.

## Reproducing the finite experiment

Run from the repository root with Python 3. The two configurations are illustrative truncations. They use identical run lengths and identical squared-norm allocations. The first evaluates (8) with $1/A_j$ equal to the supplied energy, disjoint consecutive sign windows and the stated number of trials from each stage. The second evaluates centered zero-word counts with supplied marker depths and window length twice the longest run. The finite experiment allows the trial counts, lengths and energies to be varied independently. The infinite proofs make further growth choices.

~~~sh
python3 scripts/995/erdos995_probe.py erdos --stage 1/2 32 3 3 --stage 1/4 128 24 2 --samples 4096 --seed 995
python3 scripts/995/erdos995_probe.py spike --stage 1/2 8 3 3 --stage 1/4 12 24 2 --samples 4096 --seed 995
~~~

Each sample uses a single shared binary expansion, generated only at the required slots. All blocks, including later ones, contribute at every dilate. In spike mode slots have the largest requested depth and shorter markers use the leading bits. The exponent spacing equals the slot width. Exponent runs are translated forward if needed to keep the sequence increasing. The program groups coincident contributions by their triangular or trapezoidal multiplicities. It also computes the population RMS from same-slot covariances $\min(p,q)-pq$ with zero cross-slot covariance. Thus the finite-$N$ second moments can be checked without fitting a simulation. Energies in the CSV are exact fractions. RMS values and sample ratios use floating-point arithmetic. [Python probe](../../scripts/995/erdos995_probe.py)

| Model | $N$ | $\|f\|_2^2$ | Population RMS of $A_N$ | Sample RMS | Largest sampled $A_N/\sqrt{\log\log N}$ | Samples above that scale |
|---|---:|---:|---:|---:|---:|---:|
| Linear signs | 21 | 3/4 | 0.67039 | 0.67788 | 2.48701 | 257/4096 |
| Sparse spikes | 21 | 3/4 | 0.60134 | 0.59763 | 5.37282 | 215/4096 |
| Linear signs | 93 | 3/4 | 0.51144 | 0.50739 | 1.59357 | 32/4096 |
| Sparse spikes | 93 | 3/4 | 0.45167 | 0.46228 | 4.23254 | 116/4096 |

At $N=93$ the sparse function has a smaller population RMS and larger observed positive excursions. These are sample maxima at the indicated endpoints. Every finite truncation is bounded. The almost-everywhere limsup follows from the infinite schedule, the summable failure probabilities and the deterministic lower bound on all other contributions.

The two seeded commands above reproduce the four displayed rows. The population RMS is computed separately from the same-slot covariance formula.
