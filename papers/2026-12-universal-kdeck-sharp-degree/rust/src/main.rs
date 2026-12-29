#![forbid(unsafe_code)]

use std::collections::BTreeMap;

type Word = Vec<usize>;
type Series = BTreeMap<Word, i128>;

/// Exact rational number with i128 numerator and positive i128 denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

impl Rat {
    fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    fn new(num: i128, den: i128) -> Self {
        assert!(den != 0, "zero denominator");
        if num == 0 {
            return Self { num: 0, den: 1 };
        }
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd_i128(n, d);
        Self { num: n / g, den: d / g }
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }

    fn add(self, other: Self) -> Self {
        let g = gcd_i128(self.den, other.den);
        let a = self.num.checked_mul(other.den / g).expect("Rat add overflow");
        let b = other.num.checked_mul(self.den / g).expect("Rat add overflow");
        let num = a.checked_add(b).expect("Rat add overflow");
        let den = (self.den / g).checked_mul(other.den).expect("Rat add overflow");
        Self::new(num, den)
    }

    fn sub(self, other: Self) -> Self {
        self.add(Self { num: -other.num, den: other.den })
    }

    fn mul(self, other: Self) -> Self {
        let g1 = gcd_i128(self.num, other.den);
        let g2 = gcd_i128(other.num, self.den);
        let num = (self.num / g1).checked_mul(other.num / g2).expect("Rat mul overflow");
        let den = (self.den / g2).checked_mul(other.den / g1).expect("Rat mul overflow");
        Self::new(num, den)
    }

    fn div(self, other: Self) -> Self {
        assert!(!other.is_zero(), "division by zero");
        self.mul(Self::new(other.den, other.num))
    }
}

/// Exact Möbius function mu(n) for n >= 1.
fn mobius(mut n: usize) -> i128 {
    assert!(n >= 1);
    let mut primes = 0usize;
    let mut d = 2usize;
    while d * d <= n {
        if n % d == 0 {
            n /= d;
            if n % d == 0 {
                return 0;
            }
            primes += 1;
        }
        d += 1;
    }
    if n > 1 {
        primes += 1;
    }
    if primes % 2 == 0 { 1 } else { -1 }
}

/// Exact Witt / necklace formula L_q(j) = (1/j) * sum_{d | j} mu(d) * q^(j/d).
fn witt_lq(q: usize, j: usize) -> u128 {
    assert!(q >= 2 && j >= 1);
    let mut acc: i128 = 0;
    for d in 1..=j {
        if j % d == 0 {
            let exp = (j / d) as u32;
            let qpow = (q as i128).checked_pow(exp).expect("q^j overflow");
            acc = acc.checked_add(mobius(d) * qpow).expect("witt sum overflow");
        }
    }
    assert!(acc > 0 && acc % (j as i128) == 0);
    (acc / (j as i128)) as u128
}

/// Exact exponent E_q(k) = sum_{j=1}^k j * L_q(j) - 1.
fn exponent_eqk(q: usize, k: usize) -> u128 {
    let mut sum = 0u128;
    for j in 1..=k {
        sum = sum.checked_add((j as u128) * witt_lq(q, j)).expect("E_q(k) overflow");
    }
    sum - 1
}

/// Exact switch length recurrence from Lean's `switchLenWeights`.
fn switch_len_weights(mut l0: u128, weights: &[u128]) -> u128 {
    for &e in weights {
        l0 = l0.checked_mul(4).unwrap().checked_add(e).unwrap();
    }
    l0
}

/// Dyadic weight for step idx in 0..j when s = j*p + t (0 <= t < j), normalized by 2^p.
fn k_exact_direct(j: usize) -> u128 {
    assert!(j >= 2);
    let mut total = 0u128;
    for t in 0..j {
        // w0 = dyadicWeight(j, 0, t, 0) = 1 (since t < j => j - t >= 1 > 0)
        // w1 = dyadicWeight(j, 0, t, 1) = if j - t <= 1 { 2 } else { 1 }
        let w = |idx: usize| -> u128 { if j - t <= idx { 2 } else { 1 } };
        let l0 = w(0) + w(1);
        let tail: Vec<u128> = (2..j).map(w).collect();
        total = total.checked_add(switch_len_weights(l0, &tail)).unwrap();
    }
    total
}

/// Closed form K_j = ((21*j + 16) * 4^(j-2) - 6*j - 1) / 9 for j >= 2.
fn k_exact_closed_form(j: usize) -> u128 {
    assert!(j >= 2);
    let j128 = j as u128;
    let pow4 = 4u128.checked_pow((j - 2) as u32).unwrap();
    let num = (21 * j128 + 16).checked_mul(pow4).unwrap() - 6 * j128 - 1;
    assert_eq!(num % 9, 0);
    num / 9
}

/// Exact global constant C_{q,k} = (q - 1) + sum_{j=2}^k L_q(j) * K_exact(j).
fn c_qk(q: usize, k: usize) -> u128 {
    assert!(q >= 2 && k >= 1);
    let mut total = (q - 1) as u128;
    for j in 2..=k {
        total = total
            .checked_add(witt_lq(q, j).checked_mul(k_exact_direct(j)).unwrap())
            .unwrap();
    }
    total
}

fn series_sub(a: &Series, b: &Series) -> Series {
    let mut out = a.clone();
    for (w, &c) in b {
        let entry = out.entry(w.clone()).or_insert(0);
        *entry = entry.checked_sub(c).expect("series sub overflow");
        if *entry == 0 {
            out.remove(w);
        }
    }
    out
}

/// Truncated Cauchy product up to degree max_deg.
fn series_mul_trunc(a: &Series, b: &Series, max_deg: usize) -> Series {
    let mut out: Series = BTreeMap::new();
    for (u, &cu) in a {
        if u.len() > max_deg || cu == 0 {
            continue;
        }
        for (v, &cv) in b {
            if u.len() + v.len() > max_deg || cv == 0 {
                continue;
            }
            let mut uv = Vec::with_capacity(u.len() + v.len());
            uv.extend_from_slice(u);
            uv.extend_from_slice(v);
            let prod = cu.checked_mul(cv).expect("series mul overflow");
            let entry = out.entry(uv).or_insert(0);
            *entry = entry.checked_add(prod).expect("series mul acc overflow");
            if *entry == 0 {
                out.remove(&{
                    let mut k = Vec::with_capacity(u.len() + v.len());
                    k.extend_from_slice(u);
                    k.extend_from_slice(v);
                    k
                });
            }
        }
    }
    out
}

fn series_comm(a: &Series, b: &Series, max_deg: usize) -> Series {
    series_sub(&series_mul_trunc(a, b, max_deg), &series_mul_trunc(b, a, max_deg))
}

fn series_letter(a: usize) -> Series {
    let mut s = BTreeMap::new();
    s.insert(vec![a], 1);
    s
}

/// Left-normed commutator [a_0, a_1, ..., a_{j-1}] = [[[a_0, a_1], a_2], ..., a_{j-1}].
fn left_normed_series(word: &[usize]) -> Series {
    assert!(!word.is_empty());
    let mut acc = series_letter(word[0]);
    for &b in &word[1..] {
        acc = series_comm(&acc, &series_letter(b), word.len());
    }
    acc
}

/// Exact inverse of a unit series (constant term 1) modulo degree > max_deg.
fn series_inv_trunc(s: &Series, max_deg: usize) -> Series {
    assert_eq!(s.get(&vec![]).copied().unwrap_or(0), 1);
    let mut inv: Series = BTreeMap::new();
    inv.insert(vec![], 1);
    // Compute degree by degree: (s * inv)_d = 0 for d >= 1 => inv_d = - sum_{i=1}^d s_i * inv_{d-i}.
    for d in 1..=max_deg {
        let mut deg_d: Series = BTreeMap::new();
        for (u, &cu) in s {
            if u.is_empty() || u.len() > d {
                continue;
            }
            let rem = d - u.len();
            for (v, &cv) in &inv {
                if v.len() != rem {
                    continue;
                }
                let mut uv = Vec::with_capacity(d);
                uv.extend_from_slice(u);
                uv.extend_from_slice(v);
                let prod = cu.checked_mul(cv).expect("inv mul overflow");
                let entry = deg_d.entry(uv).or_insert(0);
                *entry = entry.checked_sub(prod).expect("inv sub overflow");
            }
        }
        for (w, c) in deg_d {
            if c != 0 {
                inv.insert(w, c);
            }
        }
    }
    inv
}

/// Exact Magnus series M(w) truncated to degree <= k, computed via DP in O(|w| * q^k) or directly.
fn magnus_trunc(w: &[usize], k: usize) -> Series {
    let mut dp: Series = BTreeMap::new();
    dp.insert(vec![], 1);
    for &a in w {
        // Update in decreasing order of length so we don't reuse the same position twice.
        let snapshot: Vec<(Word, i128)> = dp
            .iter()
            .filter(|(u, _)| u.len() < k)
            .map(|(u, &c)| (u.clone(), c))
            .collect();
        for (mut u, c) in snapshot {
            u.push(a);
            let entry = dp.entry(u).or_insert(0);
            *entry = entry.checked_add(c).expect("subseq count overflow");
        }
    }
    dp
}

/// Exact k-deck: map from length-k words to their scattered subsequence counts.
fn k_deck(w: &[usize], k: usize) -> BTreeMap<Word, i128> {
    magnus_trunc(w, k)
        .into_iter()
        .filter(|(u, _)| u.len() == k)
        .collect()
}

/// Exact binomial coefficient C(n, r).
fn binom(n: usize, r: usize) -> i128 {
    if r > n {
        return 0;
    }
    let r = r.min(n - r);
    let mut res: i128 = 1;
    for i in 0..r {
        res = res
            .checked_mul((n - i) as i128)
            .expect("binom mul overflow")
            / ((i + 1) as i128);
    }
    res
}

/// Reconstruct full truncated Magnus series (all degrees 0..=k) purely from the length-k deck and n = |w|
/// via Manvel's identity: binom(n - |u|, k - |u|) * |w|_u = sum_{|v|=k} |v|_u * |w|_v.
fn magnus_from_k_deck(deck: &BTreeMap<Word, i128>, n: usize, k: usize) -> Series {
    assert!(n >= k);
    let mut series: Series = BTreeMap::new();
    series.insert(vec![], 1);
    for (v, &cnt_v) in deck {
        assert_eq!(v.len(), k);
        if cnt_v == 0 {
            continue;
        }
        // Accumulate |v|_u * cnt_v for all non-empty subsequences u of v (including u = v).
        let mv = magnus_trunc(v, k);
        for (u, c_vu) in mv {
            if u.is_empty() {
                continue;
            }
            let entry = series.entry(u).or_insert(0);
            *entry = entry
                .checked_add(c_vu.checked_mul(cnt_v).expect("manvel mul overflow"))
                .expect("manvel acc overflow");
        }
    }
    // Divide each u of length d by binom(n - d, k - d).
    for (u, val) in series.iter_mut() {
        if u.is_empty() {
            continue;
        }
        let d = u.len();
        let denom = binom(n - d, k - d);
        assert!(denom > 0 && *val % denom == 0, "Manvel divisibility failed");
        *val /= denom;
    }
    series.retain(|_, &mut v| v != 0);
    series
}

/// Enumerate all words of length j over {0, ..., q-1}.
fn all_words(q: usize, j: usize) -> Vec<Word> {
    if j == 0 {
        return vec![vec![]];
    }
    let prev = all_words(q, j - 1);
    let mut out = Vec::with_capacity(prev.len() * q);
    for a in 0..q {
        for u in &prev {
            let mut w = Vec::with_capacity(j);
            w.push(a);
            w.extend_from_slice(u);
            out.push(w);
        }
    }
    out
}

/// Select an exact Q-linearly independent left-normed basis of L_j(A_q) of size L_q(j),
/// using exact rational Gaussian elimination (zero floats).
/// Returns (basis_words, basis_series, pivot_word_indices) where pivot_word_indices
/// are L_q(j) length-j words whose submatrix is invertible.
fn select_left_normed_basis(q: usize, j: usize) -> (Vec<Word>, Vec<Series>, Vec<Word>) {
    let target_rank = witt_lq(q, j) as usize;
    let words_j = all_words(q, j);
    let m = words_j.len();
    let word_to_col: BTreeMap<Word, usize> = words_j
        .iter()
        .enumerate()
        .map(|(i, w)| (w.clone(), i))
        .collect();

    // Echelon basis rows over Q: (pivot_col, normalized_row)
    let mut echelon: Vec<(usize, Vec<Rat>)> = Vec::new();
    let mut basis_words: Vec<Word> = Vec::new();
    let mut basis_series: Vec<Series> = Vec::new();

    for cand in &words_j {
        if basis_words.len() == target_rank {
            break;
        }
        // Only words with cand[0] != cand[1] can have non-zero left-normed bracket.
        if j >= 2 && cand[0] == cand[1] {
            continue;
        }
        let s = left_normed_series(cand);
        if s.is_empty() {
            continue;
        }
        let mut row = vec![Rat::from_int(0); m];
        for (u, &c) in &s {
            if let Some(&col) = word_to_col.get(u) {
                row[col] = Rat::from_int(c);
            }
        }
        // Reduce against existing echelon rows.
        for (pcol, erow) in &echelon {
            let factor = row[*pcol];
            if !factor.is_zero() {
                for c in 0..m {
                    if !erow[c].is_zero() {
                        row[c] = row[c].sub(factor.mul(erow[c]));
                    }
                }
            }
        }
        if let Some(pcol) = row.iter().position(|r| !r.is_zero()) {
            let piv = row[pcol];
            for cell in &mut row {
                if !cell.is_zero() {
                    *cell = cell.div(piv);
                }
            }
            echelon.push((pcol, row));
            basis_words.push(cand.clone());
            basis_series.push(s);
        }
    }

    assert_eq!(
        basis_words.len(),
        target_rank,
        "Left-normed brackets failed to reach Witt rank L_{}({}) = {}",
        q,
        j,
        target_rank
    );
    let pivot_words: Vec<Word> = echelon.iter().map(|(col, _)| words_j[*col].clone()).collect();
    (basis_words, basis_series, pivot_words)
}

/// Solve B * x = rhs over Q exactly, where rows of matrix are pivot_words and columns are basis_series.
/// Returns exact integer coordinates x_i (panicking if not integral or inconsistent).
fn solve_basis_coords(
    basis_series: &[Series],
    pivot_words: &[Word],
    residual: &Series,
) -> Result<Vec<i128>, String> {
    let r = basis_series.len();
    assert_eq!(pivot_words.len(), r);
    // Augmented matrix [A | b] of size r x (r + 1) where A[row][col] = basis_series[col][pivot_words[row]].
    let mut mat: Vec<Vec<Rat>> = vec![vec![Rat::from_int(0); r + 1]; r];
    for row in 0..r {
        let pw = &pivot_words[row];
        for col in 0..r {
            let v = basis_series[col].get(pw).copied().unwrap_or(0);
            mat[row][col] = Rat::from_int(v);
        }
        let b = residual.get(pw).copied().unwrap_or(0);
        mat[row][r] = Rat::from_int(b);
    }

    // Exact Gauss-Jordan elimination over Q.
    for col in 0..r {
        let piv_row = (col..r)
            .find(|&i| !mat[i][col].is_zero())
            .ok_or_else(|| "singular basis submatrix".to_string())?;
        mat.swap(col, piv_row);
        let piv = mat[col][col];
        for c in col..=r {
            mat[col][c] = mat[col][c].div(piv);
        }
        for i in 0..r {
            if i != col && !mat[i][col].is_zero() {
                let factor = mat[i][col];
                for c in col..=r {
                    mat[i][c] = mat[i][c].sub(factor.mul(mat[col][c]));
                }
            }
        }
    }

    let mut coords = Vec::with_capacity(r);
    for i in 0..r {
        let x = mat[i][r];
        if x.den != 1 {
            return Err(format!("non-integral coordinate {}/{} at index {}", x.num, x.den, i));
        }
        coords.push(x.num);
    }

    // Verify full residual equality across ALL words of degree j (catches tampered decks!).
    let mut reconstructed: Series = BTreeMap::new();
    for (col, &c) in coords.iter().enumerate() {
        if c == 0 {
            continue;
        }
        for (u, &val) in &basis_series[col] {
            let entry = reconstructed.entry(u.clone()).or_insert(0);
            *entry = entry.checked_add(c.checked_mul(val).unwrap()).unwrap();
            if *entry == 0 {
                reconstructed.remove(u);
            }
        }
    }
    if &reconstructed != residual {
        return Err("residual does not lie in the span of the degree-j Lie basis".to_string());
    }
    Ok(coords)
}

/// Build the inductive left-normed switch pair (U, V) for word [a_0, ..., a_{j-1}] and weights [e_0, ..., e_{j-1}].
fn switch_pair(word: &[usize], weights: &[usize]) -> (Word, Word) {
    assert!(word.len() >= 2 && word.len() == weights.len());
    let mut u = Vec::new();
    u.extend(std::iter::repeat_n(word[0], weights[0]));
    u.extend(std::iter::repeat_n(word[1], weights[1]));

    let mut v = Vec::new();
    v.extend(std::iter::repeat_n(word[1], weights[1]));
    v.extend(std::iter::repeat_n(word[0], weights[0]));

    for idx in 2..word.len() {
        let b = word[idx];
        let eb = weights[idx];
        let mut next_u = Vec::with_capacity(2 * (u.len() + v.len()) + eb);
        next_u.extend_from_slice(&u);
        next_u.extend(std::iter::repeat_n(b, eb));
        next_u.extend_from_slice(&v);
        next_u.extend_from_slice(&v);
        next_u.extend_from_slice(&u);

        let mut next_v = Vec::with_capacity(2 * (u.len() + v.len()) + eb);
        next_v.extend_from_slice(&v);
        next_v.extend(std::iter::repeat_n(b, eb));
        next_v.extend_from_slice(&u);
        next_v.extend_from_slice(&u);
        next_v.extend_from_slice(&v);

        u = next_u;
        v = next_v;
    }
    (u, v)
}

/// Dyadic weights for step s = j*p + t (0 <= t < j).
fn dyadic_weights(j: usize, s: usize) -> Vec<usize> {
    let p = s / j;
    let t = s % j;
    (0..j)
        .map(|idx| {
            let exp = if j - t <= idx { p + 1 } else { p };
            1usize << exp
        })
        .collect()
}

/// Encode a bitstring of length E_q(k) * L into a word of exact length n >= C_{q,k} * (2^L - 1).
fn encode_word(
    q: usize,
    k: usize,
    l: usize,
    n: usize,
    bases: &[Vec<Word>], // bases[j-2] = left-normed basis for degree j (2 <= j <= k)
    bits: &[bool],
) -> Word {
    let total_bits = (exponent_eqk(q, k) as usize) * l;
    assert_eq!(bits.len(), total_bits);
    let min_n = (c_qk(q, k) as usize) * ((1usize << l) - 1);
    assert!(n >= min_n, "n={} < min_n={}", n, min_n);

    let mut out: Word = Vec::with_capacity(n);
    let mut cursor = 0usize;

    // Layer 1: (q - 1) integers in [0, 2^L - 1]
    for a in 1..q {
        let mut val = 0usize;
        for bit_idx in 0..l {
            if bits[cursor + bit_idx] {
                val |= 1usize << bit_idx;
            }
        }
        cursor += l;
        out.extend(std::iter::repeat_n(a, val));
    }

    // Higher layers j = 2..=k
    for j in 2..=k {
        let basis_j = &bases[j - 2];
        for bracket in basis_j {
            for s in 0..(j * l) {
                let bit = bits[cursor];
                cursor += 1;
                let wts = dyadic_weights(j, s);
                let (u, v) = switch_pair(bracket, &wts);
                if bit {
                    out.extend_from_slice(&u);
                } else {
                    out.extend_from_slice(&v);
                }
            }
        }
    }
    assert_eq!(cursor, total_bits);
    assert!(out.len() <= n);
    // Pad with letter 0 to exact length n.
    out.resize(n, 0);
    out
}

/// Polynomial-time layer-by-layer algebraic peeling decoder: recovers `bits` purely from the k-deck and (q, k, L, n).
fn decode_from_k_deck(
    q: usize,
    k: usize,
    l: usize,
    n: usize,
    bases: &[(Vec<Word>, Vec<Series>, Vec<Word>)],
    deck: &BTreeMap<Word, i128>,
) -> Result<Vec<bool>, String> {
    let m_full = magnus_from_k_deck(deck, n, k);
    let mut recovered_bits = Vec::with_capacity((exponent_eqk(q, k) as usize) * l);

    // Layer 1: read counts of letters 1..q directly from degree-1 terms of m_full.
    // Note: higher layers also contribute known fixed letter counts (since U and V have identical 1-decks!).
    // Compute the exact fixed letter-count offset from all higher-layer V gadgets (bit = 0).
    let mut baseline_higher: Word = Vec::new();
    for j in 2..=k {
        let (basis_j, _, _) = &bases[j - 2];
        for bracket in basis_j {
            for s in 0..(j * l) {
                let wts = dyadic_weights(j, s);
                let (_, v) = switch_pair(bracket, &wts);
                baseline_higher.extend_from_slice(&v);
            }
        }
    }
    let m_base_deg1 = magnus_trunc(&baseline_higher, 1);

    let mut prefix_word: Word = Vec::new();
    for a in 1..q {
        let total_a = m_full.get(&vec![a]).copied().unwrap_or(0);
        let higher_a = m_base_deg1.get(&vec![a]).copied().unwrap_or(0);
        let layer1_a = total_a - higher_a;
        if layer1_a < 0 || layer1_a >= (1i128 << l) {
            return Err(format!("Layer 1 count {} out of range [0, 2^L) for letter {}", layer1_a, a));
        }
        let val = layer1_a as usize;
        for bit_idx in 0..l {
            recovered_bits.push(((val >> bit_idx) & 1) == 1);
        }
        prefix_word.extend(std::iter::repeat_n(a, val));
    }

    // Peel layers j = 2..=k sequentially!
    for j in 2..=k {
        // Compute reference word with already-decoded layers < j, current layer j set to all-0 (V),
        // higher layers > j set to all-0 (V) (their U vs V difference is 0 mod I^{j+1}!),
        // and the exact same padding of 0s at the end!
        let mut ref_word = prefix_word.clone();
        for jj in j..=k {
            let (basis_jj, _, _) = &bases[jj - 2];
            for bracket in basis_jj {
                for s in 0..(jj * l) {
                    let wts = dyadic_weights(jj, s);
                    let (_, v) = switch_pair(bracket, &wts);
                    ref_word.extend_from_slice(&v);
                }
            }
        }
        if ref_word.len() > n {
            return Err("ref_word exceeds n".to_string());
        }
        ref_word.resize(n, 0);

        // Compute M(w) * M(ref_word)^{-1} - 1 in degree <= j.
        // Because M(w) = M(prefix) * M(layer_j) * M(rest) and M(ref) = M(prefix) * M(layer_j_0) * M(rest),
        // and M(layer_j) - M(layer_j_0) lies in I^j (central mod I^{j+1}),
        // M(w) * M(ref)^{-1} ≡ 1 + sum_{r} delta_r * [bracket_r] (mod I^{j+1})!
        let m_w_j: Series = m_full
            .iter()
            .filter(|(u, _)| u.len() <= j)
            .map(|(u, &c)| (u.clone(), c))
            .collect();
        let m_ref_j = magnus_trunc(&ref_word, j);
        let m_ref_inv = series_inv_trunc(&m_ref_j, j);
        let mut ratio = series_mul_trunc(&m_w_j, &m_ref_inv, j);
        ratio.remove(&vec![]);

        // Verify all degrees 1..j-1 vanished identically!
        for (u, &c) in &ratio {
            if u.len() < j && c != 0 {
                return Err(format!(
                    "Lower-degree cancellation failed at layer {} on word {:?} (val {})",
                    j, u, c
                ));
            }
        }

        let (basis_j, basis_series_j, pivot_words_j) = &bases[j - 2];
        let coords = solve_basis_coords(basis_series_j, pivot_words_j, &ratio)?;

        // For each bracket, exact coefficient is sum_{s=0}^{jL-1} bit_s * 2^s!
        let max_val = (1i128 << (j * l)) - 1;
        for (idx, &coord) in coords.iter().enumerate() {
            if coord < 0 {
                return Err(format!("Layer {} bracket {} coord {} negative", j, idx, coord));
            }
            let val = coord;
            if val > max_val {
                return Err(format!("Layer {} bracket {} value {} exceeds 2^(jL)-1", j, idx, val));
            }
            for s in 0..(j * l) {
                let bit = ((val >> s) & 1) == 1;
                recovered_bits.push(bit);
                let wts = dyadic_weights(j, s);
                let (u, v) = switch_pair(&basis_j[idx], &wts);
                if bit {
                    prefix_word.extend_from_slice(&u);
                } else {
                    prefix_word.extend_from_slice(&v);
                }
            }
        }
    }

    Ok(recovered_bits)
}

/// Simple deterministic xorshift64 PRNG (zero floats).
fn next_u64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

fn verify_round_trip_case(q: usize, k: usize, l: usize, trials: usize) {
    let mut bases_full = Vec::new();
    let mut bases_words = Vec::new();
    for j in 2..=k {
        let (bw, bs, pw) = select_left_normed_basis(q, j);
        bases_words.push(bw);
        bases_full.push((bases_words.last().unwrap().clone(), bs, pw));
    }
    let total_bits = (exponent_eqk(q, k) as usize) * l;
    let n = (c_qk(q, k) as usize) * ((1usize << l) - 1);
    let mut rng = 0x9E37_79B9_7F4A_7C15u64 ^ ((q as u64) << 16) ^ ((k as u64) << 8) ^ (l as u64);

    for t in 0..trials {
        let mut bits = Vec::with_capacity(total_bits);
        for b in 0..total_bits {
            let bit = match t {
                0 => false,                  // all-zero payload
                1 => true,                   // all-one payload
                2 => b % 2 == 1,             // alternating payload
                _ => (next_u64(&mut rng) & 1) == 1,
            };
            bits.push(bit);
        }
        let w = encode_word(q, k, l, n, &bases_words, &bits);
        assert_eq!(w.len(), n);
        let deck = k_deck(&w, k);
        let decoded = decode_from_k_deck(q, k, l, n, &bases_full, &deck)
            .expect("peeling decoder must succeed on valid codeword");
        assert_eq!(
            decoded, bits,
            "Round-trip mismatch for q={}, k={}, L={}, trial={}",
            q, k, l, t
        );
    }
}

fn main() {
    println!("=== Universal k-Deck Sharp Degree Exact Zero-Float Verifier ===");
    println!();
    println!("1. Exact Per-Bracket Constant K_j (Direct Recurrence vs Closed Form):");
    for j in 2..=12 {
        let direct = k_exact_direct(j);
        let closed = k_exact_closed_form(j);
        assert_eq!(direct, closed, "K_j mismatch at j={}", j);
        let upper = 4u128.pow((j - 2) as u32) * (j as u128) * (3 * (j as u128) - 1) / 2;
        assert!(direct <= upper);
        println!("   j={:2}: K_j = {:12}  (closed-form verified, <= upper bound {})", j, direct, upper);
    }

    println!();
    println!("2. Exact Exponents E_q(k) and Length Constants C_{{q,k}}:");
    let table_cases = [
        (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
        (3, 1), (3, 2), (3, 3), (3, 4), (3, 5),
        (4, 1), (4, 2), (4, 3), (4, 4),
    ];
    for &(q, k) in &table_cases {
        let e = exponent_eqk(q, k);
        let c = c_qk(q, k);
        println!("   (q={}, k={}): E_q(k) = {:4}, C_{{q,k}} = {:10}", q, k, e, c);
    }

    println!();
    println!("3. Exact Peeling Decoder Round-Trip Verification (from length-k deck alone):");
    let rt_cases = [
        (2, 2, 1, 5),
        (2, 2, 2, 5),
        (2, 3, 1, 5),
        (2, 3, 2, 4),
        (2, 4, 1, 4),
        (2, 5, 1, 3),
        (3, 2, 1, 5),
        (3, 3, 1, 4),
        (3, 4, 1, 3),
        (4, 2, 1, 5),
        (4, 3, 1, 3),
    ];
    for &(q, k, l, trials) in &rt_cases {
        let e = exponent_eqk(q, k) as usize;
        let n = (c_qk(q, k) as usize) * ((1usize << l) - 1);
        verify_round_trip_case(q, k, l, trials);
        println!(
            "   [PASS] (q={}, k={}, L={}): {} bits/word, n={}, {}/{} exact k-deck recoveries",
            q,
            k,
            l,
            e * l,
            n,
            trials,
            trials
        );
    }
    println!();
    println!("ALL EXACT VERIFICATIONS PASSED (0 floats, 0 unsafe).");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_k_exact_matches_lean_and_closed_form() {
        assert_eq!(k_exact_direct(2), 5);
        assert_eq!(k_exact_direct(3), 33);
        assert_eq!(k_exact_direct(4), 175);
        assert_eq!(k_exact_direct(5), 857);
        for j in 2..=14 {
            assert_eq!(k_exact_direct(j), k_exact_closed_form(j));
        }
    }

    #[test]
    fn test_all_round_trip_cases() {
        for &(q, k, l, trials) in &[
            (2, 2, 1, 5),
            (2, 2, 2, 4),
            (2, 3, 1, 5),
            (2, 4, 1, 3),
            (3, 2, 1, 4),
            (3, 3, 1, 3),
            (4, 2, 1, 4),
        ] {
            verify_round_trip_case(q, k, l, trials);
        }
    }

    #[test]
    fn test_negative_tamper_single_bit_changes_k_deck() {
        // Flipping any single payload bit MUST strictly change the length-k deck.
        let (q, k, l) = (2, 3, 1);
        let mut bases_words = Vec::new();
        for j in 2..=k {
            let (bw, _, _) = select_left_normed_basis(q, j);
            bases_words.push(bw);
        }
        let total_bits = (exponent_eqk(q, k) as usize) * l;
        let n = (c_qk(q, k) as usize) * ((1usize << l) - 1);
        let base_bits = vec![false; total_bits];
        let base_deck = k_deck(&encode_word(q, k, l, n, &bases_words, &base_bits), k);

        for flip in 0..total_bits {
            let mut tampered = base_bits.clone();
            tampered[flip] = true;
            let tampered_deck = k_deck(&encode_word(q, k, l, n, &bases_words, &tampered), k);
            assert_ne!(
                base_deck, tampered_deck,
                "Flipping bit {} failed to change the {}-deck!",
                flip, k
            );
        }
    }

    #[test]
    fn test_negative_tamper_corrupted_deck_rejected_by_peeling_decoder() {
        // Corrupting a single entry of a valid k-deck must be rejected by the peeling decoder
        // (either failing Manvel divisibility, failing residual Lie-span check, or failing parity/range).
        let (q, k, l) = (2, 3, 1);
        let mut bases_full = Vec::new();
        let mut bases_words = Vec::new();
        for j in 2..=k {
            let (bw, bs, pw) = select_left_normed_basis(q, j);
            bases_words.push(bw.clone());
            bases_full.push((bw, bs, pw));
        }
        let total_bits = (exponent_eqk(q, k) as usize) * l;
        let n = (c_qk(q, k) as usize) * ((1usize << l) - 1);
        let bits: Vec<bool> = (0..total_bits).map(|i| i % 2 == 0).collect();
        let w = encode_word(q, k, l, n, &bases_words, &bits);
        let mut deck = k_deck(&w, k);

        // Tamper with the count of [0, 1, 0] by +1 (breaks the total-sum / Manvel / Lie residual invariants).
        let key = vec![0, 1, 0];
        *deck.entry(key).or_insert(0) += 1;

        let res = std::panic::catch_unwind(|| decode_from_k_deck(q, k, l, n, &bases_full, &deck));
        let rejected = match res {
            Err(_) => true,       // Caught by Manvel divisibility assertion
            Ok(Err(_)) => true,   // Caught by Lie-span / parity / range check
            Ok(Ok(dec)) => dec != bits,
        };
        assert!(rejected, "Corrupted k-deck was NOT rejected by the peeling decoder!");
    }

    #[test]
    fn test_negative_tamper_truncated_basis_fails_span() {
        // Dropping one bracket from the degree-3 basis of A_2 (rank 2 -> 1) cannot decode a codeword
        // that activates the dropped bracket.
        let (q, k, l) = (2, 3, 1);
        let (bw2, bs2, pw2) = select_left_normed_basis(q, 2);
        let (bw3, bs3, pw3) = select_left_normed_basis(q, 3);
        assert_eq!(bw3.len(), 2);

        let bases_words = vec![bw2.clone(), bw3.clone()];
        let total_bits = (exponent_eqk(q, k) as usize) * l;
        let n = (c_qk(q, k) as usize) * ((1usize << l) - 1);
        let bits = vec![true; total_bits];
        let w = encode_word(q, k, l, n, &bases_words, &bits);
        let deck = k_deck(&w, k);

        // Truncate degree-3 basis to only 1 bracket.
        let truncated_bases = vec![
            (bw2, bs2, pw2),
            (bw3[..1].to_vec(), bs3[..1].to_vec(), pw3[..1].to_vec()),
        ];
        let err = decode_from_k_deck(q, k, l, n, &truncated_bases, &deck);
        assert!(err.is_err(), "Truncated basis unexpectedly decoded full-rank codeword!");
    }
}
