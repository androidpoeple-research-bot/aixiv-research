// Zero-floating-point Rust Bareiss & exact LDL^T verifier for r=2 (quartic) SOS
// certificates of the 2D Triangular Bilinear-Biquadratic (BBQ) Heisenberg Model.
// Uses pure i128 integer arithmetic ONLY (zero f32/f64, zero unsafe, zero external crates).

use std::env;
use std::fs;
use std::time::Instant;

#[derive(Clone, Debug)]
struct QuarticCert {
    name: String,
    j_num: i128,
    j_den: i128,
    k_num: i128,
    k_den: i128,
    lam_num: i128,
    lam_den: i128,
    scale_den: i128,
    l1: [[i128; 3]; 3],
    d1: [i128; 3],
    q1: [[i128; 3]; 3],
    l2: [[i128; 4]; 4],
    d2: [i128; 4],
    q2: [[i128; 4]; 4],
}

fn parse_int_field(src: &str, key: &str) -> Result<i128, String> {
    let pat = format!("\"{}\"", key);
    let pos = src.find(&pat).ok_or_else(|| format!("missing key {}", key))?;
    let rest = &src[pos + pat.len()..];
    let colon = rest.find(':').ok_or_else(|| format!("missing colon for {}", key))?;
    let val_str = rest[colon + 1..].trim_start();
    let end = val_str
        .find(|c: char| !c.is_ascii_digit() && c != '-')
        .unwrap_or(val_str.len());
    val_str[..end]
        .parse::<i128>()
        .map_err(|e| format!("bad int for {}: {}", key, e))
}

fn parse_str_field(src: &str, key: &str) -> Result<String, String> {
    let pat = format!("\"{}\"", key);
    let pos = src.find(&pat).ok_or_else(|| format!("missing key {}", key))?;
    let rest = &src[pos + pat.len()..];
    let colon = rest.find(':').ok_or_else(|| format!("missing colon for {}", key))?;
    let val_str = rest[colon + 1..].trim_start();
    if !val_str.starts_with('"') {
        return Err(format!("expected string for {}", key));
    }
    let after = &val_str[1..];
    let end = after.find('"').ok_or_else(|| format!("unterminated string {}", key))?;
    Ok(after[..end].to_string())
}

fn parse_int_list(src: &str, key: &str) -> Result<Vec<i128>, String> {
    let pat = format!("\"{}\"", key);
    let pos = src.find(&pat).ok_or_else(|| format!("missing key {}", key))?;
    let rest = &src[pos + pat.len()..];
    let lb = rest.find('[').ok_or_else(|| format!("missing [ for {}", key))?;
    let mut depth = 0usize;
    let mut end = 0usize;
    for (idx, ch) in rest[lb..].char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    end = lb + idx + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    let slice = &rest[lb..end];
    let mut out = Vec::new();
    let mut cur = String::new();
    for ch in slice.chars() {
        if ch.is_ascii_digit() || ch == '-' {
            cur.push(ch);
        } else if !cur.is_empty() {
            out.push(cur.parse::<i128>().map_err(|e| format!("bad int in {}: {}", key, e))?);
            cur.clear();
        }
    }
    Ok(out)
}

fn load_cert(path: &str) -> Result<QuarticCert, String> {
    let src = fs::read_to_string(path).map_err(|e| format!("read {}: {}", path, e))?;
    let l1v = parse_int_list(&src, "L1_int")?;
    let d1v = parse_int_list(&src, "D1_int")?;
    let q1v = parse_int_list(&src, "Q1_int")?;
    let l2v = parse_int_list(&src, "L2_int")?;
    let d2v = parse_int_list(&src, "D2_int")?;
    let q2v = parse_int_list(&src, "Q2_int")?;
    if l1v.len() != 9 || d1v.len() != 3 || q1v.len() != 9 {
        return Err("bad Q1 dimensions".into());
    }
    if l2v.len() != 16 || d2v.len() != 4 || q2v.len() != 16 {
        return Err("bad Q2 dimensions".into());
    }
    let mut l1 = [[0i128; 3]; 3];
    let mut q1 = [[0i128; 3]; 3];
    let mut d1 = [0i128; 3];
    for i in 0..3 {
        d1[i] = d1v[i];
        for j in 0..3 {
            l1[i][j] = l1v[i * 3 + j];
            q1[i][j] = q1v[i * 3 + j];
        }
    }
    let mut l2 = [[0i128; 4]; 4];
    let mut q2 = [[0i128; 4]; 4];
    let mut d2 = [0i128; 4];
    for i in 0..4 {
        d2[i] = d2v[i];
        for j in 0..4 {
            l2[i][j] = l2v[i * 4 + j];
            q2[i][j] = q2v[i * 4 + j];
        }
    }
    Ok(QuarticCert {
        name: parse_str_field(&src, "name")?,
        j_num: parse_int_field(&src, "j_num")?,
        j_den: parse_int_field(&src, "j_den")?,
        k_num: parse_int_field(&src, "k_num")?,
        k_den: parse_int_field(&src, "k_den")?,
        lam_num: parse_int_field(&src, "lam_num")?,
        lam_den: parse_int_field(&src, "lam_den")?,
        scale_den: parse_int_field(&src, "scale_den")?,
        l1,
        d1,
        q1,
        l2,
        d2,
        q2,
    })
}

/// Exact fraction-free Bareiss algorithm verifying all principal minors >= 0
/// (and exact rank-deficient zero-block consistency) on a symmetric integer matrix.
fn bareiss_psd_check(mat: &[Vec<i128>]) -> Result<usize, String> {
    let n = mat.len();
    for i in 0..n {
        for j in 0..n {
            if mat[i][j] != mat[j][i] {
                return Err(format!("non-symmetric at ({},{})", i, j));
            }
        }
    }
    // Check all 2^n - 1 non-empty principal minors via exact Bareiss determinant
    let mut rank = 0usize;
    for mask in 1usize..(1usize << n) {
        let idxs: Vec<usize> = (0..n).filter(|&b| (mask & (1 << b)) != 0).collect();
        let m = idxs.len();
        let mut a: Vec<Vec<i128>> = (0..m)
            .map(|r| (0..m).map(|c| mat[idxs[r]][idxs[c]]).collect())
            .collect();
        let det = bareiss_det(&mut a)?;
        if det < 0 {
            return Err(format!("negative principal minor {} for subset {:?}", det, idxs));
        }
        if det > 0 && m > rank {
            rank = m;
        }
    }
    Ok(rank)
}

fn bareiss_det(a: &mut [Vec<i128>]) -> Result<i128, String> {
    let n = a.len();
    let mut sign: i128 = 1;
    let mut prev_piv: i128 = 1;
    for k in 0..n {
        if a[k][k] == 0 {
            let mut swap_row = None;
            for r in (k + 1)..n {
                if a[r][k] != 0 {
                    swap_row = Some(r);
                    break;
                }
            }
            match swap_row {
                Some(r) => {
                    a.swap(k, r);
                    sign = -sign;
                }
                None => return Ok(0),
            }
        }
        let piv = a[k][k];
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = a[i][j]
                    .checked_mul(piv)
                    .and_then(|v| v.checked_sub(a[i][k].checked_mul(a[k][j])?))
                    .ok_or_else(|| "i128 overflow in Bareiss".to_string())?;
                if num % prev_piv != 0 {
                    return Err("Bareiss exact divisibility violated".into());
                }
                a[i][j] = num / prev_piv;
            }
            a[i][k] = 0;
        }
        prev_piv = piv;
    }
    Ok(sign * a[n - 1][n - 1])
}

fn verify_cert(c: &QuarticCert) -> Result<(usize, usize), String> {
    if c.j_den <= 0 || c.k_den <= 0 || c.lam_den <= 0 || c.scale_den <= 0 {
        return Err("non-positive denominator".into());
    }
    // 1. Check D1 >= 0, D2 >= 0
    for k in 0..3 {
        if c.d1[k] < 0 {
            return Err(format!("negative D1[{}]={}", k, c.d1[k]));
        }
    }
    for k in 0..4 {
        if c.d2[k] < 0 {
            return Err(format!("negative D2[{}]={}", k, c.d2[k]));
        }
    }
    // 2. Exact LDL^T reconstruction for Q1 (3x3) and Q2 (4x4)
    for i in 0..3 {
        for j in 0..3 {
            let mut s: i128 = 0;
            for k in 0..3 {
                s += c.l1[i][k] * c.d1[k] * c.l1[j][k];
            }
            if s != c.q1[i][j] {
                return Err(format!("Q1 LDL^T mismatch at ({},{})", i, j));
            }
        }
    }
    for i in 0..4 {
        for j in 0..4 {
            let mut s: i128 = 0;
            for k in 0..4 {
                s += c.l2[i][k] * c.d2[k] * c.l2[j][k];
            }
            if s != c.q2[i][j] {
                return Err(format!("Q2 LDL^T mismatch at ({},{})", i, j));
            }
        }
    }
    // 3. Independent Bareiss PSD check on all principal minors of Q1 and Q2
    let q1_vec: Vec<Vec<i128>> = c.q1.iter().map(|r| r.to_vec()).collect();
    let q2_vec: Vec<Vec<i128>> = c.q2.iter().map(|r| r.to_vec()).collect();
    let r1 = bareiss_psd_check(&q1_vec)?;
    let r2 = bareiss_psd_check(&q2_vec)?;

    // 4. Exact 10-monomial quartic polynomial identity modulo ||S_a||^2 - 1
    let tr_const = c.q1[0][0] + c.q1[1][1] + c.q1[2][2] + c.q2[0][0];
    if tr_const * c.lam_den != (-c.lam_num) * c.scale_den {
        return Err("const/trace identity mismatch".into());
    }
    let g01 = (c.q1[0][1] + c.q1[1][0]) + (c.q2[0][1] + c.q2[1][0]);
    let g12 = (c.q1[1][2] + c.q1[2][1]) + (c.q2[0][2] + c.q2[2][0]);
    let g20 = (c.q1[0][2] + c.q1[2][0]) + (c.q2[0][3] + c.q2[3][0]);
    if g01 * c.j_den != c.j_num * c.scale_den
        || g12 * c.j_den != c.j_num * c.scale_den
        || g20 * c.j_den != c.j_num * c.scale_den
    {
        return Err("linear J bond identity mismatch".into());
    }
    if c.q2[1][1] * c.k_den != c.k_num * c.scale_den
        || c.q2[2][2] * c.k_den != c.k_num * c.scale_den
        || c.q2[3][3] * c.k_den != c.k_num * c.scale_den
    {
        return Err("quartic K bond^2 identity mismatch".into());
    }
    if c.q2[1][2] + c.q2[2][1] != 0
        || c.q2[2][3] + c.q2[3][2] != 0
        || c.q2[1][3] + c.q2[3][1] != 0
    {
        return Err("quartic cross-term identity mismatch".into());
    }
    Ok((r1, r2))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("Usage: tri_bbq_verifier <cert1.json> ...");
        std::process::exit(1);
    }
    let mut passed = 0usize;
    for path in &args {
        let t0 = Instant::now();
        let cert = load_cert(path).unwrap_or_else(|e| {
            eprintln!("LOAD FAIL {}: {}", path, e);
            std::process::exit(1);
        });
        let (r1, r2) = verify_cert(&cert).unwrap_or_else(|e| {
            eprintln!("VERIFY FAIL {}: {}", cert.name, e);
            std::process::exit(1);
        });
        let us = t0.elapsed().as_nanos() as u128 / 1000;
        println!(
            "PASS {:<16} | J={}/{} K={}/{} | lam={}/{} | S={} | rank=(Q1:{}/3, Q2:{}/4) | {} us",
            cert.name, cert.j_num, cert.j_den, cert.k_num, cert.k_den,
            cert.lam_num, cert.lam_den, cert.scale_den, r1, r2, us
        );
        passed += 1;
    }
    println!("All {}/{} quartic r=2 certificates verified with ZERO floating-point arithmetic.", passed, args.len());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_quartic_verify_and_tamper_rejection() {
        // Exact cert at J=4/5, K=3/5, lam=-3/4:
        // Q1 = (1/10)*[[1,1,1],[1,1,1],[1,1,1]], Q2 = diag-shifted with c0=9/20, c1=3/10, diag=3/5
        // Scale S=20: Q1_int = 2*J3, Q2_int = [[9,6,6,6],[6,12,0,0],[6,0,12,0],[6,0,0,12]]
        let cert = QuarticCert {
            name: "test_4_5_3_5".into(),
            j_num: 4,
            j_den: 5,
            k_num: 3,
            k_den: 5,
            lam_num: -3,
            lam_den: 4,
            scale_den: 20,
            l1: [[1, 0, 0], [1, 1, 0], [1, 0, 1]],
            d1: [2, 0, 0],
            q1: [[2, 2, 2], [2, 2, 2], [2, 2, 2]],
            l2: [[1, 1, 1, 0], [2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0]],
            d2: [3, 3, 3, 0],
            q2: [[9, 6, 6, 6], [6, 12, 0, 0], [6, 0, 12, 0], [6, 0, 0, 12]],
        };
        let (r1, r2) = verify_cert(&cert).expect("valid cert must pass");
        assert_eq!((r1, r2), (1, 3));
        // Tamper lam_num -> must fail!
        let mut bad = cert.clone();
        bad.lam_num = -2;
        assert!(verify_cert(&bad).is_err());
        // Tamper Q2 to be indefinite -> must fail!
        let mut bad2 = cert.clone();
        bad2.d2[1] = -1;
        assert!(verify_cert(&bad2).is_err());
    }
}
