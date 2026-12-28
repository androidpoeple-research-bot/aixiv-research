# Research Charter: Analytic $m \to 1$ Replica Limit and Continuity of Non-Abelian Dihedral-Gram Multi-Entropy ($q \ge 4$)

- **Slug**: `2026-12-dihedral-gram-replica-limit`
- **Campaign ID**: `2026-12-dihedral-gram-replica-limit`
- **Seed Origin**: `SEED-08` in `.night-relay/PROBLEM_BACKLOG.md` (distilled by `D0` from Theorem 1 of `2026-12-nonabelian-gram-multientropy`, `aiXiv:2612.09088`).
- **Category**: `math-ph` / `quant-ph`
- **Date Anchor**: `2026-12-28`
- **Formalization Tier (`D3`)**: `TIER_C_TARGETED_HYBRID` (Hybrid Tier A/B/C mix-and-match in Lean 4.37.1: `Init`/`Std` core + Tier B `Batteries`/`Aesop` as needed + targeted Mathlib leaf submodules via local `XDG_CACHE_HOME=/tmp/xdg-cache /usr/local/bin/lake exe cache get <Mathlib.Submodule>`, zero umbrella imports, zero `sorry`, zero `native_decide`; GitHub Actions `OFFLOAD_SPEC.md` fallback only if dependency footprint exceeds local sandbox headroom).

## Mathematical Setup

From Theorem 1 of `aiXiv:2612.09088`, for every $q \ge 3$, $m \ge 1$, and finite-dimensional Hermitian state $\rho$ on $\bigotimes_{j=1}^{q-1} \mathcal{H}_{A_j}$, the non-abelian group $G_{q,m} = D_{2m} \times \mathbb{Z}_2^{q-3}$ (order $2^{q-2} m$) with involutive party generators
$$g_1 = (s,0), \qquad g_k = (1,e_k) \;\;(2 \le k \le q-2), \qquad g_{q-1} = (rs,0), \qquad g_q = (1,0)$$
yields the exact slice-Gram trace identity
$$Z_{D_{2m} \times \mathbb{Z}_2^{q-3}}(\rho) = \operatorname{Tr}(\mathcal{K}^m), \qquad \mathcal{K} := M M^\dagger \succeq 0, \qquad \operatorname{Tr}\mathcal{K} = Z_{\mathbb{Z}_2^{q-2}}(\rho).$$
Whenever $\operatorname{Tr}\mathcal{K} > 0$, define the normalized slice Gram operator
$$\hat{\mathcal{K}} := \frac{\mathcal{K}}{\operatorname{Tr}\mathcal{K}} \succeq 0, \qquad \operatorname{Tr}\hat{\mathcal{K}} = 1,$$
its $m$-th Rényi dihedral-Gram multi-entropy
$$S_m^{\mathrm{DG}}(A_1 : \dots : A_q) := \frac{1}{2^{q-2}(1-m)} \ln \frac{Z_{D_{2m} \times \mathbb{Z}_2^{q-3}}(\rho)}{\big(Z_{\mathbb{Z}_2^{q-2}}(\rho)\big)^m} = \frac{1}{2^{q-2}(1-m)} \ln \operatorname{Tr}(\hat{\mathcal{K}}^m),$$
and its analytic $m \to 1$ replica limit
$$S^{\mathrm{DG}}(A_1 : \dots : A_q) := \lim_{m \to 1} S_m^{\mathrm{DG}}(A_1 : \dots : A_q) = -\frac{1}{2^{q-2}} \operatorname{Tr}\!\big(\hat{\mathcal{K}} \ln \hat{\mathcal{K}}\big).$$

## Campaign Questions & Target Theorems

1. **Exact Analytic $m \to 1$ Replica Limit & Spectral Properties ($q \ge 4$)**: Establish exact convergence $\lim_{m \to 1^+} S_m^{\mathrm{DG}} = S^{\mathrm{DG}}$ for finite-dimensional $\hat{\mathcal{K}}$ (via spectral simplex representation $\sum_i \lambda_i^m$ with $\lambda_i \ge 0, \sum_i \lambda_i = 1$), sharp dimensional bounds $0 \le S^{\mathrm{DG}} \le \frac{1}{2^{q-2}} \ln \operatorname{rank}(\mathcal{K}) \le \frac{1}{2^{q-2}} \ln \min(d_1, d_{q-1})^{2^{q-2}}$, additivity on tensor-product states, and exact behavior on canonical multipartite states (GHZ, W, cluster, product).
2. **Fannes–Audenaert-Type Continuity Bound**: Establish an explicit continuity bound on $|S^{\mathrm{DG}}(\rho) - S^{\mathrm{DG}}(\sigma)|$ in terms of the trace distance $T(\hat{\mathcal{K}}(\rho), \hat{\mathcal{K}}(\sigma))$ and a state-level Lipschitz/stability bound relating $\|\hat{\mathcal{K}}(\rho) - \hat{\mathcal{K}}(\sigma)\|_1$ to $\|\rho - \sigma\|_1$ (explicitly tracking the $\operatorname{Tr}\mathcal{K} = Z_{\mathbb{Z}_2^{q-2}}(\rho)$ denominator threshold).
3. **Subadditivity & Multipartite LOCC / Party-Merging Dichotomy ($q \ge 4$)**: Probe and settle (via exact/high-precision Rust search + analytic proof or explicit counterexample) whether $S^{\mathrm{DG}}$ obeys:
   - subadditivity / strong-subadditivity-type inequalities across subsystem splits;
   - multipartite LOCC monotonicity or party-merging monotonicity (extending or contrasting with Abel Jansma's `arXiv:2612.25622` disproof of abelian Rényi multi-entropy merging monotonicity at $n \ge 3, q > 3$ and Gadde–Jain `arXiv:2512.xxxxx` / Coxeter LOCC classification). If LOCC or party-merging monotonicity fails for $q \ge 4$, extract a minimal exact algebraic counterexample witness and certify it in Lean 4.

## Campaign DAG (`N1`–`N4`)

- **`N1` (Rust Exact/Spectral Probe & Live Premise Check)**: Live-verify prior art boundary (Jansma `arXiv:2612.25622`, Berthière–Gaudin `arXiv:2509.00593`, Harper et al. `arXiv:2506.10396`, Gadde–Jain Coxeter LOCC results, and any 2026 follow-ups). Build `#![forbid(unsafe_code)]` Rust probes on $q = 4$ (4-qubit and mixed states) evaluating $\mathcal{K}$, $\hat{\mathcal{K}}$, $S_m^{\mathrm{DG}}$, and $S^{\mathrm{DG}}$ to test (a) subadditivity, (b) continuity tightness, and (c) LOCC and party-merging monotonicity vs. explicit counterexample search.
- **`N2` (Hybrid Lean 4.37.1 Scaffolding & Spectral Replica-Limit Machinery)**: Initialize `papers/2026-12-dihedral-gram-replica-limit/lean/` with pinned `lean-toolchain` (`v4.37.1`) and targeted Mathlib leaf submodules fetched locally via `XDG_CACHE_HOME=/tmp/xdg-cache /usr/local/bin/lake exe cache get <Mathlib.Submodule>`. Formalize the normalized probability-simplex entropy $H(\lambda) = -\sum \lambda_i \ln \lambda_i$, the analytic replica limit $\lim_{m \to 1} \frac{1}{1-m}\ln(\sum \lambda_i^m) = H(\lambda)$, monotonicity in $m$, and exact dimensional/tensor-additivity bounds with 0 `sorry`, 0 umbrella imports, and clean `#print axioms`.
- **`N3` (Continuity Theorem & Subadditivity / LOCC-Merging Theorem or Certified Obstruction)**: Formalize the Fannes–Audenaert continuity bound for $S^{\mathrm{DG}}$ (and state-level stability bound in terms of $\operatorname{Tr}\mathcal{K}$), plus either the proved subadditivity/monotonicity theorem or the exact Lean-certified counterexample witness disproving LOCC / party-merging monotonicity at $q = 4$.
- **`N4` (Formalization-First Bilingual EN/ZH Preprints & Doc Tavern v6 Blind Audit)**: Draft standalone EN (`paper/main.tex`) and ZH (`paper/main_zh.tex`) manuscripts directly from the verified Lean 4 construction (no `PROOF_MAP.md`), run Doc Tavern v6 Strict Blind audit + `aixiv publish --dry-run`, and close the campaign to `READY_FOR_REVIEW`.
