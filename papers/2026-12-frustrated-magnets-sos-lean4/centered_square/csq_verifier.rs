//! Independent zero-floating-point Rust verifier for 2D Centered-Square Classical
//! Heisenberg SOS/LDL^T certificates.
//!
//! Verifies with 100% exact integer arithmetic (zero f32/f64):
//!   1. D_k >= 0 for all k, and Q_int == L_int * diag(D_int) * L_int^T identically.
//!   2. Independent fraction-free pivoted Bareiss LDL^T confirms Q_int >= 0 (PSD).
//!   3. Exact translation-invariant bond-class conservation:
//!        - Horizontal A-A sum = (j1 / 2) * scale_den
//!        - Vertical   A-A sum = (j1 / 2) * scale_den
//!        - Each of 4 diagonal A-B bonds = (j2 / 2) * scale_den
//!        - Both corner-corner diagonal bonds (A00-A11 and A10-A01) == 0
//!   4. Exact trace bound: Tr(Q_int) / scale_den == -lambda_num / lambda_den.

use std::env;
use std::fs;
use std::process;
use std::time::Instant;

#[derive(Debug)]
struct CsqCert {
    j1_num: i128,
    j1_den: i128,
    j2_num: i128,
    j2_den: i128,
    lambda_num: i128,
    lambda_den: i128,
    scale_den: i128,
    l_int: [[i128; 5]; 5],
    d_int: [i128; 5],
    q_int: [[i128; 5]; 5],
}

fn extract_i128(json: &str, key: &str) -> Result<i128, String> {
    let needle = format!("\"{key}\":");
    let pos = json
        .find(&needle)
        .ok_or_else(|| format!("missing key {key}"))?;
    let rest = json[pos + needle.len()..].trim_start();
    let end = rest
        .find(|c: char| !(c.is_ascii_digit() || c == '-'))
        .unwrap_or(rest.len());
    rest[..end]
        .parse::<i128>()
        .map_err(|e| format!("bad integer for {key}: {e}"))
}

fn extract_vec5(json: &str, key: &str) -> Result<[i128; 5], String> {
    let needle = format!("\"{key}\":");
    let pos = json
        .find(&needle)
        .ok_or_else(|| format!("missing key {key}"))?;
    let rest = &json[pos + needle.len()..];
    let open = rest.find('[').ok_or_else(|| format!("missing '[' for {key}"))?;
    let close = rest[open..].find(']').ok_or_else(|| format!("missing ']' for {key}"))? + open;
    let parts: Vec<&str> = rest[open + 1..close]
        .split(',')
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    if parts.len() != 5 {
        return Err(format!("{key} expected 5 elements, got {}", parts.len()));
    }
    let mut out = [0i128; 5];
    for (i, p) in parts.iter().enumerate() {
        out[i] = p
            .parse::<i128>()
            .map_err(|e| format!("bad int in {key}[{i}]: {e}"))?;
    }
    Ok(out)
}

fn extract_mat5x5(json: &str, key: &str) -> Result<[[i128; 5]; 5], String> {
    let needle = format!("\"{key}\":");
    let pos = json
        .find(&needle)
        .ok_or_else(|| format!("missing key {key}"))?;
    let rest = &json[pos + needle.len()..];
    let open = rest.find('[').ok_or_else(|| format!("missing '[' for {key}"))?;
    let mut mat = [[0i128; 5]; 5];
    let mut cursor = open + 1;
    for (r, row) in mat.iter_mut().enumerate() {
        let ro = rest[cursor..]
            .find('[')
            .ok_or_else(|| format!("missing row {r} '[' for {key}"))?
            + cursor;
        let rc = rest[ro..]
            .find(']')
            .ok_or_else(|| format!("missing row {r} ']' for {key}"))?
            + ro;
        let parts: Vec<&str> = rest[ro + 1..rc]
            .split(',')
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .collect();
        if parts.len() != 5 {
            return Err(format!("{key}[{r}] expected 5 elements, got {}", parts.len()));
        }
        for (c, p) in parts.iter().enumerate() {
            row[c] = p
                .parse::<i128>()
                .map_err(|e| format!("bad int in {key}[{r}][{c}]: {e}"))?;
        }
        cursor = rc + 1;
    }
    Ok(mat)
}

fn parse_cert(json: &str) -> Result<CsqCert, String> {
    Ok(CsqCert {
        j1_num: extract_i128(json, "j1_num")?,
        j1_den: extract_i128(json, "j1_den")?,
        j2_num: extract_i128(json, "j2_num")?,
        j2_den: extract_i128(json, "j2_den")?,
        lambda_num: extract_i128(json, "lambda_num")?,
        lambda_den: extract_i128(json, "lambda_den")?,
        scale_den: extract_i128(json, "scale_den")?,
        l_int: extract_mat5x5(json, "L_int")?,
        d_int: extract_vec5(json, "D_int")?,
        q_int: extract_mat5x5(json, "Q_int")?,
    })
}

/// Exact integer fraction-free pivoted Bareiss LDL^T PSD verification on a 5x5 matrix.
fn bareiss_psd_5x5(mut a: [[i128; 5]; 5]) -> Result<usize, String> {
    for i in 0..5 {
        for j in (i + 1)..5 {
            if a[i][j] != a[j][i] {
                return Err(format!("Q not symmetric at ({i},{j})"));
            }
        }
    }
    let mut prev_piv: i128 = 1;
    for k in 0..5 {
        let mut piv_idx = None;
        for (i, row) in a.iter().enumerate().skip(k) {
            if row[i] < 0 {
                return Err(format!("negative Bareiss diagonal at step {k}, idx {i}"));
            }
            if piv_idx.is_none() && row[i] > 0 {
                piv_idx = Some(i);
            }
        }
        let Some(p) = piv_idx else {
            for (i, row) in a.iter().enumerate().skip(k) {
                for (j, &v) in row.iter().enumerate().skip(k) {
                    if v != 0 {
                        return Err(format!("nonzero off-diagonal ({i},{j})={v} with zero diagonal"));
                    }
                }
            }
            return Ok(k);
        };
        if p != k {
            a.swap(k, p);
            for row in &mut a {
                row.swap(k, p);
            }
        }
        let piv = a[k][k];
        for i in (k + 1)..5 {
            let aik = a[i][k];
            for j in i..5 {
                let num = piv
                    .checked_mul(a[i][j])
                    .and_then(|x| x.checked_sub(aik.checked_mul(a[k][j])?))
                    .ok_or_else(|| "i128 overflow in Bareiss".to_string())?;
                if num % prev_piv != 0 {
                    return Err(format!("Bareiss exact division failed at step {k}, ({i},{j})"));
                }
                let upd = num / prev_piv;
                a[i][j] = upd;
                a[j][i] = upd;
            }
        }
        prev_piv = piv;
    }
    Ok(5)
}

fn verify_csq_cert(cert: &CsqCert) -> Result<usize, String> {
    if cert.j1_den <= 0 || cert.j2_den <= 0 || cert.lambda_den <= 0 || cert.scale_den <= 0 {
        return Err("all denominators must be strictly positive".to_string());
    }

    // 1. Verify D_k >= 0 and Q_int == L_int * diag(D_int) * L_int^T identically.
    for (k, &dk) in cert.d_int.iter().enumerate() {
        if dk < 0 {
            return Err(format!("D_int[{k}] = {dk} < 0"));
        }
    }
    for i in 0..5 {
        for j in 0..5 {
            let mut sum = 0i128;
            for k in 0..5 {
                sum += cert.d_int[k] * cert.l_int[i][k] * cert.l_int[j][k];
            }
            if sum != cert.q_int[i][j] {
                return Err(format!(
                    "LDL^T mismatch at ({i},{j}): got {sum}, expected {}",
                    cert.q_int[i][j]
                ));
            }
        }
    }

    // 2. Independent exact Bareiss PSD verification on Q_int.
    let rank = bareiss_psd_5x5(cert.q_int)?;

    // 3. Exact translation-invariant bond-class conservation on sites:
    //    0: A00, 1: A10, 2: A01, 3: A11, 4: B00.
    //    Each undirected bond appears twice in sum_{i,j} Q_ij S_i.S_j.
    let q = &cert.q_int;
    let horiz_aa = (q[0][1] + q[1][0]) + (q[2][3] + q[3][2]);
    let vert_aa = (q[0][2] + q[2][0]) + (q[1][3] + q[3][1]);
    let diag_a00_a11 = q[0][3] + q[3][0];
    let diag_a10_a01 = q[1][2] + q[2][1];
    let ab_bonds = [
        q[0][4] + q[4][0],
        q[1][4] + q[4][1],
        q[2][4] + q[4][2],
        q[3][4] + q[4][3],
    ];

    // Check horiz_aa / scale_den == j1_num / (2 * j1_den)
    if horiz_aa * (2 * cert.j1_den) != cert.j1_num * cert.scale_den {
        return Err(format!("horizontal A-A bond mismatch: {horiz_aa}"));
    }
    if vert_aa * (2 * cert.j1_den) != cert.j1_num * cert.scale_den {
        return Err(format!("vertical A-A bond mismatch: {vert_aa}"));
    }
    if diag_a00_a11 != 0 || diag_a10_a01 != 0 {
        return Err(format!(
            "non-zero corner-corner diagonal bonds: ({diag_a00_a11}, {diag_a10_a01})"
        ));
    }
    for (idx, &ab) in ab_bonds.iter().enumerate() {
        if ab * (2 * cert.j2_den) != cert.j2_num * cert.scale_den {
            return Err(format!("A-B bond {idx} mismatch: {ab}"));
        }
    }

    // 4. Exact trace bound: Tr(Q_int) / scale_den == -lambda_num / lambda_den.
    let trace_q: i128 = (0..5).map(|i| q[i][i]).sum();
    if trace_q * cert.lambda_den != -cert.lambda_num * cert.scale_den {
        return Err(format!(
            "trace bound mismatch: Tr(Q)={trace_q}, scale_den={}, lambda={}/{}",
            cert.scale_den, cert.lambda_num, cert.lambda_den
        ));
    }

    Ok(rank)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: {} <cert1.json> [cert2.json ...]", args[0]);
        process::exit(2);
    }
    let mut all_ok = true;
    for path in &args[1..] {
        let t0 = Instant::now();
        let text = fs::read_to_string(path).unwrap_or_else(|e| {
            eprintln!("FAIL {path}: {e}");
            process::exit(1);
        });
        match parse_cert(&text).and_then(|c| verify_csq_cert(&c).map(|r| (c, r))) {
            Ok((c, rank)) => {
                let us = t0.elapsed().as_secs_f64() * 1e6;
                println!(
                    "PASS {path} | J2={}/{} | lambda={}/{} | rank={rank}/5 | scale_den={} | {us:.1} us",
                    c.j2_num, c.j2_den, c.lambda_num, c.lambda_den, c.scale_den
                );
            }
            Err(e) => {
                eprintln!("FAIL {path}: {e}");
                all_ok = false;
            }
        }
    }
    if !all_ok {
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bareiss_accepts_rank3_psd_and_rejects_tampered() {
        // Exact J2 = 1 Gram matrix scaled by 8:
        let q = [
            [2, 1, 1, 0, 2],
            [1, 2, 0, 1, 2],
            [1, 0, 2, 1, 2],
            [0, 1, 1, 2, 2],
            [2, 2, 2, 2, 4],
        ];
        assert_eq!(bareiss_psd_5x5(q), Ok(3));

        // Tamper diagonal downward by 1 (breaks PSD!)
        let mut q_bad = q;
        q_bad[4][4] = 3;
        assert!(bareiss_psd_5x5(q_bad).is_err());
    }
}
