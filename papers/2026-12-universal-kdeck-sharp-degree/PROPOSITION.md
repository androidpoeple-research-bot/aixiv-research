# Campaign Proposition: Unconditional Sharp Degree of Distinct $k$-Decks for All $(q, k)$

## Target Open Problem
- **Conjecture 8.1 of Nilforoushan & Parvaresh (`arXiv:2609.23106v2`, 29 Sep 2026)**:
  For alphabet size $q \ge 2$, subsequence length $k \ge 1$, and word length $n \ge 1$, let $D_{q,k}(n)$ be the number of distinct $k$-decks (multisets of length-$k$ scattered subsequences) of words in $\Sigma_q^n$ where $\Sigma_q = \{0, 1, \dots, q-1\}$. Let
  $$L_q(j) = \frac{1}{j} \sum_{d \mid j} \mu(d) q^{j/d}, \qquad E_q(k) = \sum_{j=1}^k j L_q(j) - 1.$$
  Nilforoushan & Parvaresh proved $D_{q,k}(n) = O_{q,k}(n^{E_q(k)})$ for all $q \ge 2, k \ge 1$, proved matching lower bounds only for $k = 2$ (all $q$) and $(q, k) = (2, 3)$, and conjectured:
  $$D_{q,k}(n) = \Theta_{q,k}\!\left(n^{E_q(k)}\right) \quad \text{for all } q \ge 2,\; k \ge 1.$$

## Main Theorem (Unconditional Resolution for All $q \ge 2, k \ge 1$)
For every integer $q \ge 2$ and every integer $k \ge 1$, define the explicit constant
$$K_j = \frac{(21j + 16)4^{j-2} - 6j - 1}{9} \quad (j \ge 2), \qquad C_{q,k} = (q - 1) + \sum_{j=2}^{k} L_q(j) K_j,$$
(with the empty sum $C_{q,1} = q - 1$ when $k = 1$; note $K_2 = 5, K_3 = 33, K_4 = 175, K_5 = 857$, and $K_j \le 4^{j-2}\frac{j(3j-1)}{2}$).
Then:
1. **Explicit Dyadic Injection**: For every integer $L \ge 1$ and every $n \ge C_{q,k}(2^L - 1)$ (which satisfies $n \ge k$ since $C_{q,k} \ge k$ for all $q \ge 2, k \ge 1$), there is an explicit injective map
   $$\Phi_{q,k,L,n} : \{0, 1\}^{E_q(k) L} \longrightarrow \Sigma_q^n$$
   such that distinct bitstrings map to words with **distinct length-$k$ decks**. Consequently,
   $$D_{q,k}(n) \ge 2^{E_q(k) L}.$$
2. **Asymptotic Sharpness**: For every $n \ge C_{q,k}$, choosing $L = \lfloor \log_2(1 + n / C_{q,k}) \rfloor \ge 1$ yields
   $$D_{q,k}(n) > \left(\frac{n}{2 C_{q,k}}\right)^{E_q(k)}.$$
   (For $n < k$, $D_{q,k}(n) = 1$ trivially since all length-$k$ subsequence counts vanish.) Combined with the upper bound $D_{q,k}(n) = O_{q,k}(n^{E_q(k)})$ of Nilforoushan & Parvaresh (`arXiv:2609.23106v2`), this settles Conjecture 8.1 unconditionally:
   $$D_{q,k}(n) = \Theta_{q,k}\!\left(n^{E_q(k)}\right) \quad \text{for all } q \ge 2,\; k \ge 1.$$
3. **Explicit Polynomial-Time Encoder & Algebraic Peeling Decoder**: $\Phi_{q,k,L,n}$ runs in $O_{q,k}(n)$ time and space, and its inverse recovers all $E_q(k) L$ bits from the length-$k$ deck in polynomial time via layer-by-layer Magnus-coefficient peeling ($j = 1, 2, \dots, k$).

## Proof Architecture & Standard Attribution
1. **Magnus Embedding & Length-$k$ Deck Reduction** (Standard: Magnus 1935; Manvel et al. 1991, Lemma 1; Lothaire 1997):
   $\mu : \Sigma_q^* \to \mathbb{Z}\langle\langle\Sigma_q\rangle\rangle$ with $\mu(a) = 1 + a$, $\mu(uv) = \mu(u)\mu(v)$ satisfies $[u]\mu(w) = X_u(w)$. For $n \ge k$ and $|v| \le k$, $\sum_{|u|=k} X_v(u) X_u(w) = \binom{n-|v|}{k-|v|} X_v(w)$ with $\binom{n-|v|}{k-|v|} > 0$, so equal $k$-decks on $\Sigma_q^n$ imply equal $\le k$-decks (i.e. $\mu(w) \equiv \mu(w') \pmod{I^{k+1}}$).
2. **Universal Commutator Lifting Lemma** (New):
   For any $j \ge 2$, equal-length $P_+, P_- \in \Sigma_q^*$ with $\mu(P_+) - \mu(P_-) \equiv \Delta_j \pmod{I^{j+1}}$ ($\Delta_j$ homogeneous of degree $j$), any $b \in \Sigma_q$, and any $e \ge 1$, the equal-length lifted pair
   $$C_+ = P_+ b^e P_- P_- P_+, \qquad C_- = P_- b^e P_+ P_+ P_-$$
   has $|C_+| = |C_-| = 4|P_+| + e$ and satisfies
   $$\mu(C_+) - \mu(C_-) \equiv e[\Delta_j, b] \pmod{I^{j+2}},$$
   because $\Delta_j^2 \in I^{2j} \subseteq I^{j+2}$ and both $\Delta_j$ and $[\Delta_j, R_1]$ cancel identically. Inducting from $(a_1^{x_1} a_2^{x_2}, a_2^{x_2} a_1^{x_1})$ at $j = 2$ yields, for any $(a_1, \dots, a_j) \in \Sigma_q^j$ (with $a_1 \ne a_2$ for nontrivial brackets) and $(x_1, \dots, x_j) \in \mathbb{Z}_{\ge 1}^j$, a pair $(W_+, W_-)$ of exact length $4^{j-2}(x_1 + x_2) + \sum_{r=3}^j 4^{j-r} x_r$ with $W_+ \equiv_{j-1} W_-$ and degree-$j$ Magnus delta $(\prod_{r=1}^j x_r) [\cdots[[a_1, a_2], a_3], \dots, a_j]$.
3. **Free Lie Algebra Rank & Left-Normed Spanning** (Standard + Constructive Lean 4 Basis):
   Standard Lyndon bracketings $\{b(\ell) : \ell \in \mathrm{Lyn}_q(j)\}$ satisfy $[\ell] b(\ell) = 1$ and $[u] b(\ell) = 0$ for $u <_{\mathrm{lex}} \ell$, hence are $\mathbb{Z}$-linearly independent of cardinality $L_q(j)$. By Jacobi induction, **left-normed** brackets $[\cdots[[a_1, a_2], a_3], \dots, a_j]$ span $\mathcal{L}_j(\Sigma_q)$ over $\mathbb{Z}$. Hence by Steinitz exchange over $\mathbb{Q}$, there exist $L_q(j)$ $\mathbb{Q}$-linearly (thus $\mathbb{Z}$-linearly) independent left-normed brackets $\lambda_{j,1}, \dots, \lambda_{j, L_q(j)} \in \mathbb{Z}\langle\Sigma_q\rangle_j$.
4. **Dyadic Multi-Layer Encoding & Layer-by-Layer Injectivity**:
   - **Layer $j = 1$** (separate from $j \ge 2$): Encode $q - 1 = L_q(1) - 1$ integers $m_{1,a} \in \{0, \dots, 2^L - 1\}$ ($a \in \{1, \dots, q-1\}$) via blocks $a^{m_{1,a}} 0^{2^L - 1 - m_{1,a}}$ of length $(q-1)(2^L - 1)$. Basis $\{a - 0 : 1 \le a \le q-1\}$ is linearly independent in $I/I^2$.
   - **Layers $2 \le j \le k$**: For each basis left-normed bracket $\lambda_{j,r}$ ($1 \le r \le L_q(j)$), encode a $jL$-bit integer $m_{j,r} = \sum_{s=0}^{jL-1} \varepsilon_s 2^s$ by concatenating $jL$ switches; bit $s = jp + t$ ($0 \le p < L$, $0 \le t < j$) places $2^{p+1}$ on the **last $t$** (smallest-weight) coordinates and $2^p$ on the first $j - t$ coordinates (product $= (2^{p+1})^t (2^p)^{j-t} = 2^{jp+t} = 2^s$), emitting $W_+^{(s)}$ if $\varepsilon_s = 1$ and $W_-^{(s)}$ if $\varepsilon_s = 0$ (equal length independent of $\varepsilon_s$, summing to exact $K_j(2^L - 1)$ per bracket).
   - **Right padding**: Append $0^{n - N_{q,k}(L)}$ where $N_{q,k}(L) = C_{q,k}(2^L - 1) \le n$.
   - **Injectivity**: By induction on $j = 1, \dots, k$, agreeing on layers $< j$ gives identical prefixes $U_{<j}$ and $\equiv_j$-equivalent suffixes $U_{>j}$ (including right padding). Modulo $I^{j+1}$, $\mu(w) - \mu(w') \equiv \sum_r (m_{j,r} - m'_{j,r})\lambda_{j,r}$ (or $\sum_{a=1}^{q-1} (m_{1,a} - m'_{1,a})(a - 0)$ for $j = 1$), so linear independence forces $m_{j,r} = m'_{j,r}$.

## Campaign DAG (`TIER_A_INIT_STD`, Pure Lean 4.37.1 `Init`)
- `N1_MAGNUS_DECK_REDUCTION`: `lean/UniversalKDeck/MagnusAlgebra.lean` — Words, subsequence counts $X_u(w)$, truncated Magnus algebra $\mathbb{Z}\langle\Sigma_q\rangle_{\le k}$, multiplicativity, and Manvel length-$k$ deck reduction for $n \ge k$.
- `N2_UNIVERSAL_COMMUTATOR_LIFT`: `lean/UniversalKDeck/CommutatorLift.lean` — Universal Commutator Lifting Lemma ($C_+, C_-$), inductive left-normed switch family $(W_+, W_-)$, exact length identity, and degree-$j$ Lie bracket coefficient.
- `N3_LYNDON_LIE_RANK`: `lean/UniversalKDeck/LyndonLieRank.lean` — Lyndon words, standard Lyndon bracketing triangularity, left-normed Jacobi spanning, custom `Q` rational arithmetic + Steinitz exchange yielding $L_q(j)$ $\mathbb{Z}$-linearly independent left-normed brackets.
- `N4_DYADIC_ENCODING_MAIN_THEOREM`: `lean/UniversalKDeck/DyadicLowerBound.lean` & `Verify.lean` — Exact dyadic multi-layer encoder $\Phi_{q,k,L,n}$, exact length $N_{q,k}(L) = C_{q,k}(2^L - 1)$, layer-by-layer injectivity theorem for all $q \ge 2, k \ge 1, L \ge 1, n \ge C_{q,k}(2^L - 1)$, cardinality lower bound $2^{E_q(k) L} \le D_{q,k}(n)$, and `#print axioms` verification.
- `N5_RUST_VERIFIER_BILINGUAL_PAPER`: Zero-float `#![forbid(unsafe_code)]` Rust encoder/decoder + tamper tests + constant analysis + standalone EN (`pdflatex`) & ZH (`lualatex`) PDFs + Doc Tavern v6 blind audit + `aixiv --dry-run`.
