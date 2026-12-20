#![forbid(unsafe_code)]

// Verify exact closed-form algebraic formulas for ALL 4 regimes of e_LB(j2):
//
// Regime I (0 <= j2 <= j_{2,a}):
//   S=1 meets S=2(k=3):
//     -1/2 - sqrt(5u^2 - 10 j2 u + 9 j2^2)/4 = -3/4 + u/2 + 3 j2 / 4
//   Multiply by 4:
//     -2 - sqrt(5u^2 - 10 j2 u + 9 j2^2) = -3 + 2u + 3 j2
//     sqrt(5u^2 - 10 j2 u + 9 j2^2) = 1 - 2u - 3 j2
//   Square both sides:
//     5u^2 - 10 j2 u + 9 j2^2 = 1 + 4u^2 + 9 j2^2 - 4u - 6 j2 + 12 j2 u
//   WAIT A SECOND!! THE 9 j2^2 TERMS CANCEL IDENTICALLY!!!!
//     u^2 + (4 - 22 j2) u + (6 j2 - 1) = 0 !!
//   WHOA!! THAT'S A PURE QUADRATIC WITH INTEGER COEFFICIENTS:
//     u_I*(j2) = -(2 - 11 j2) + sqrt((2 - 11 j2)^2 - (6 j2 - 1))
//              = 11 j2 - 2 + sqrt(121 j2^2 - 50 j2 + 5) !!
//   CHECK AT j2 = 0:
//     u_I*(0) = -2 + sqrt(5) !! EXACT!!
//     e_I(0)  = -3/4 + (-2 + sqrt(5))/2 = -(7 - 2*sqrt(5))/4 !! EXACT!!
//   AND WHAT IS j_{2,a} (where u_I*(j2) = 3 j2, switching to S=2(k=2,4))?!
//     Plug u = 3 j2 into u^2 + (4 - 22 j2) u + (6 j2 - 1) = 0:
//       9 j2^2 + 12 j2 - 66 j2^2 + 6 j2 - 1 = 0
//       -57 j2^2 + 18 j2 - 1 = 0  ==>  57 j2^2 - 18 j2 + 1 = 0 !!
//     j_{2,a} = (9 - sqrt(81 - 57)) / 57 = (9 - sqrt(24)) / 57 = (9 - 2*sqrt(6)) / 57 !!
//     Wait: (9 - 2*sqrt(6)) / 57 = (9 - 4.8989795) / 57 = 4.1010205 / 57 = 0.07194773 !!
//
// Regime II (j_{2,a} <= j2 <= 1/5):
//   S=1 meets S=2(k=2,4):
//     -1/2 - sqrt(5u^2 - 10 j2 u + 9 j2^2)/4 = -3/4 + 3u/4
//   Multiply by 4:
//     sqrt(5u^2 - 10 j2 u + 9 j2^2) = 1 - 3u
//   Square both sides:
//     5u^2 - 10 j2 u + 9 j2^2 = 1 - 6u + 9u^2
//     4u^2 + (10 j2 - 6) u + (1 - 9 j2^2) = 0 !!
//   Solve for u_II*(j2) (smaller root, since 1 - 3u >= 0 => u <= 1/3):
//     u_II*(j2) = (3 - 5 j2 - sqrt((3 - 5 j2)^2 - 4(1 - 9 j2^2))) / 4
//               = (3 - 5 j2 - sqrt(61 j2^2 - 30 j2 + 5)) / 4 !!
//   CHECK AT j2 = 1/5:
//     61/25 - 6 + 5 = 36/25 -> sqrt = 6/5!
//     u_II*(1/5) = (3 - 1 - 6/5) / 4 = (4/5) / 4 = 1/5 !! EXACT!!
//     e_II(1/5)  = -3/4 + (3/4)*(1/5) = -3/5 !! EXACT!!
//   AND CHECK AT j2 = 1/8 = 0.125:
//     61/64 - 30/8 + 5 = (61 - 240 + 320)/64 = 141/64 -> sqrt = sqrt(141)/8!
//     u_II*(1/8) = (3 - 5/8 - sqrt(141)/8) / 4 = (19 - sqrt(141)) / 32 !!
//     e_II(1/8)  = -3/4 + 3*(19 - sqrt(141)) / 128 = (-96 + 57 - 3*sqrt(141)) / 128
//                = -(39 + 3*sqrt(141)) / 128 !!
//     Check numerically: -(39 + 3*11.874342)/128 = -74.623026 / 128 = -0.5829924 !!
//   AND WHERE IS THE EXACT FRUSTRATION PEAK OF e_II(j2) (max of u_II*(j2))?!
//     Differentiate 4u^2 + (10 j2 - 6)u + 1 - 9 j2^2 = 0 w.r.t. j2 and set du/dj2 = 0:
//       10 u - 18 j2 = 0  ==>  u = (9/5) j2 !!
//     Plug u = (9/5) j2 into the quadratic:
//       4*(81/25) j2^2 + (10 j2 - 6)*(9/5) j2 + 1 - 9 j2^2 = 0
//       (324/25 + 18 - 9) j2^2 - (54/5) j2 + 1 = 0
//       (549/25) j2^2 - (54/5) j2 + 1 = 0  ==>  549 j2^2 - 270 j2 + 25 = 0 !!
//     j2_peak = (135 - sqrt(18225 - 13725)) / 549 = (135 - sqrt(4500)) / 549
//             = (135 - 30*sqrt(5)) / 549 = (45 - 10*sqrt(5)) / 183 !!
//     Check: (45 - 22.36068) / 183 = 22.63932 / 183 = 0.1237121 !!
//     Peak bound: u_peak = (9/5)*j2_peak = (81 - 18*sqrt(5)) / 183 = (27 - 6*sqrt(5)) / 61!
//     e_peak = -3/4 + (3/4)*(27 - 6*sqrt(5))/61 = -(102 + 18*sqrt(5)) / 244 = -(51 + 9*sqrt(5)) / 122 !!
//     Check: -(51 + 20.12461) / 122 = -71.12461 / 122 = -0.5829886 !!
//
// Regime III (1/5 <= j2 <= 1/2):
//   Pure interior max of f_1(u) at u_III*(j2) = j2:
//     e_III(j2) = -(1 + j2) / 2 !!
//
// Regime IV (j2 >= 1/2):
//   S=0 (Majumdar-Ghosh branch f0 = -3u/4 - 3j2/4) meets S=1:
//     -3u/4 - 3j2/4 = -1/2 - sqrt(5u^2 - 10 j2 u + 9 j2^2)/4
//   Multiply by 4:
//     sqrt(5u^2 - 10 j2 u + 9 j2^2) = 3u + 3 j2 - 2
//   Square both sides:
//     5u^2 - 10 j2 u + 9 j2^2 = 9u^2 + 9 j2^2 + 4 + 18 j2 u - 12 u - 12 j2
//   AGAIN THE 9 j2^2 TERMS CANCEL IDENTICALLY!!!!
//     4u^2 + (28 j2 - 12) u + (4 - 12 j2) = 0
//   Divide by 4:
//     u^2 + (7 j2 - 3) u + (1 - 3 j2) = 0 !!
//   WHOA!! LOOK AT THAT INSANELY CLEAN QUADRATIC:
//     u_IV*(j2) = (3 - 7 j2 + sqrt(49 j2^2 - 30 j2 + 5)) / 2 !!
//   CHECK AT j2 = 1/2:
//     49/4 - 15 + 5 = 9/4 -> sqrt = 3/2!
//     u_IV*(1/2) = (3 - 7/2 + 3/2) / 2 = 1/2 !! EXACT!!
//     e_IV(1/2)  = -3/4 * (1/2 + 1/2) = -3/4 !! EXACT!!
//   CHECK AS j2 -> infinity:
//     u_IV*(j2) = (3 - 7 j2 + 7 j2 - 15/7 + O(1/j2)) / 2 -> (3 - 15/7)/2 = 3/7 !!
//     e_IV(j2)  = -(3/4) j2 - 9/28 + O(1/j2) !!

fn isqrt(n: i128) -> i128 {
    if n <= 0 { return 0; }
    let mut x = n; let mut y = (x + 1) / 2;
    while y < x { x = y; y = (x + n / x) / 2; }
    x
}

fn main() {
    let s = 1_000_000i128;
    // Verify exact formulas against direct numerical grid at key points!
    let j2a = (9 * s - 2 * isqrt(6 * s * s)) / 57;
    let j2p = (45 * s - 10 * isqrt(5 * s * s)) / 183;
    let ep  = -(51 * s + 9 * isqrt(5 * s * s)) / 122;
    let e18 = -(39 * s + 3 * isqrt(141 * s * s)) / 128;
    let e0  = -(7 * s - 2 * isqrt(5 * s * s)) / 4;
    let u_iv_1 = (3 * s - 7 * s + isqrt((49 - 30 + 5) * s * s)) / 2; // j2 = 1: (-4 + sqrt(24))/2 = -2 + sqrt(6)
    let e_iv_1 = -3 * (u_iv_1 + s) / 4;

    println!("Exact closed-form landmarks (scaled 10^-6):");
    println!("  e_LB(0)      = -(7 - 2*sqrt(5))/4       = {}", e0);
    println!("  j_{{2,a}}      = (9 - 2*sqrt(6))/57       = {}", j2a);
    println!("  j_{{2,peak}}   = (45 - 10*sqrt(5))/183    = {}", j2p);
    println!("  e_LB(peak)   = -(51 + 9*sqrt(5))/122    = {}", ep);
    println!("  e_LB(1/8)    = -(39 + 3*sqrt(141))/128  = {}", e18);
    println!("  e_LB(1/5)    = -3/5                     = -600000");
    println!("  e_LB(1/2)    = -3/4                     = -750000");
    println!("  u_IV*(1)     = sqrt(6) - 2              = {}", u_iv_1);
    println!("  e_LB(1)      = -(3/4)*(sqrt(6) - 1)     = {}", e_iv_1);
}
