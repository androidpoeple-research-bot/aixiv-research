import DicyclicTransfer.TransferMatrix

/-!
# Theorem 2A & Theorem 2C: Exact 2×2 Four-Block Decomposition of W(a, b)
Proves over `Int` (zero fractions!) via an explicit integer intertwining matrix `Q`
with `Q * Q_inv = 4 * I` and `Q_inv * Q = 4 * I`:
- `W_four_block_trace` (Theorem 2A): for all `a b : Int` and all `k : Nat`,
  `Tr(Pi_swap * L_W(a,b)^(k+1)) = Tr(As^(k+1)) + Tr(Aa^(k+1)) + 2*Tr(Bp^(k+1)) - 2*Tr(Bm^(k+1))`
- `Z_dic_W_eq_P_val`: bridges `Z_dic 2 2 (k+1) (W_GInt a b)` to `P_val (k+1) (a*a) (b*b)`
- `Z_dic_3_W11_eq_neg2` (Theorem 2C): `Z_dic 2 2 3 (W_GInt 1 1) = GInt.ofInt (-2)`
-/

namespace DicyclicTransfer

/-- The 4-entry real symmetric `4×4` family `W(a, b)` over `Int` (`dA = dB = 2`):
    `W[0,0] = -a`, `W[2,2] = a`, `W[0,3] = W[3,0] = b`, all other entries `0`. -/
def W_int (a b : Int) : IntMat :=
  fun i j =>
    if i = 0 ∧ j = 0 then -a
    else if i = 2 ∧ j = 2 then a
    else if i = 0 ∧ j = 3 then b
    else if i = 3 ∧ j = 0 then b
    else 0

def W_GInt (a b : Int) : Mat :=
  fun i j => GInt.ofInt (W_int a b i j)

theorem W_GInt_hermitian (a b : Int) : isHermitian (2 * 2) (W_GInt a b) := by
  intro i j hi hj
  unfold W_GInt W_int
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | _ + 4, _ => omega
  | _, _ + 4 => omega

/-- The four `2×2` blocks parameterized by `u = a^2`, `v = b^2`. -/
def As (u v : Int) : Mat2 := ⟨u * u + v * v, u * v, 2 * (u * v), u * u⟩
def Aa (u v : Int) : Mat2 := ⟨u * u - v * v, u * v, -(2 * (u * v)), u * u⟩
def Bp (u v : Int) : Mat2 := ⟨-(u * u), -(u * v), -(u * v), -(u * u)⟩
def Bm (u v : Int) : Mat2 := ⟨-(u * u), u * v, -(u * v), -(u * u)⟩

/-- Universal polynomial `P_m(u, v)` (`m ≥ 1`). -/
def P_val (m : Nat) (u v : Int) : Int :=
  ((As u v).pow m).trace
  + ((Aa u v).pow m).trace
  + 2 * ((Bp u v).pow m).trace
  - 2 * ((Bm u v).pow m).trace

/-- Integer `16×16` transfer matrix `L_W(a, b)` for `W(a, b)`. -/
def sliceB_int (a b : Int) (a0 a1 : Nat) : IntMat :=
  fun b0 c0 => W_int a b (a0 * 2 + b0) (a1 * 2 + c0)

def L_W (a b : Int) : IntMat :=
  fun i j =>
    let a0 := unpack0 2 i; let a2 := unpack1 2 i
    let ap0 := unpack2 2 i; let ap2 := unpack3 2 i
    let a1 := unpack0 2 j; let a3 := unpack1 2 j
    let ap1 := unpack2 2 j; let ap3 := unpack3 2 j
    iMatTrace 2
      (iMatMul 2 (iMatMul 2 (sliceB_int a b a0 a1) (sliceB_int a b ap1 ap0))
                 (iMatMul 2 (sliceB_int a b a2 a3) (sliceB_int a b ap3 ap2)))

def Pi16 : IntMat :=
  fun i j => if j = piSwapIdx 2 i then 1 else 0

/-- Constant basis matrices for `L_W(a,b) = u^2 Lx + u v Ly + v^2 Lz` and `D_block = u^2 Dx + u v Dy + v^2 Dz`. -/
def Lx : IntMat := fun i j =>
  match i, j with
  | 0, 0 | 3, 3 | 5, 5 | 6, 6 | 9, 9 | 10, 10 | 12, 12 | 15, 15 => 1
  | 1, 1 | 2, 2 | 4, 4 | 7, 7 | 8, 8 | 11, 11 | 13, 13 | 14, 14 => -1
  | _, _ => 0

def Ly : IntMat := fun i j =>
  match i, j with
  | 0, 5 | 0, 10 | 5, 15 | 6, 0 | 9, 0 | 10, 15 | 15, 6 | 15, 9 => 1
  | 1, 11 | 2, 7 | 4, 14 | 7, 1 | 8, 13 | 11, 2 | 13, 4 | 14, 8 => -1
  | _, _ => 0

def Lz : IntMat := fun i j =>
  match i, j with
  | 0, 15 | 15, 0 => 1
  | _, _ => 0

def L_W_closed (u v : Int) : IntMat :=
  fun i j => u * u * Lx i j + u * v * Ly i j + v * v * Lz i j

def Dx : IntMat := fun i j =>
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => 1
  | 8, 8 | 9, 9 | 10, 10 | 11, 11 | 12, 12 | 13, 13 | 14, 14 | 15, 15 => -1
  | _, _ => 0

def Dy : IntMat := fun i j =>
  match i, j with
  | 0, 1 | 2, 3 | 12, 13 | 14, 15 => 1
  | 1, 0 => 2
  | 3, 2 => -2
  | 8, 9 | 9, 8 | 10, 11 | 11, 10 | 13, 12 | 15, 14 => -1
  | _, _ => 0

def Dz : IntMat := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 2, 2 => -1
  | _, _ => 0

def D_block (u v : Int) : IntMat :=
  fun i j => u * u * Dx i j + u * v * Dy i j + v * v * Dz i j

def PiD : IntMat :=
  fun i j =>
    if i = j then
      if i = 6 ∨ i = 7 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 then -1 else 1
    else 0

def Q_mat : IntMat :=
  fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 15 => 1
    | 1, 5 => 1 | 1, 10 => 1 | 1, 6 => 1 | 1, 9 => 1
    | 2, 0 => 1 | 2, 15 => -1
    | 3, 5 => 1 | 3, 10 => 1 | 3, 6 => -1 | 3, 9 => -1
    | 4, 3 => 1 | 5, 12 => 1
    | 6, 5 => 1 | 6, 10 => -1
    | 7, 6 => 1 | 7, 9 => -1
    | 8, 1 => 1 | 8, 2 => 1
    | 9, 7 => 1 | 9, 11 => 1
    | 10, 4 => 1 | 10, 8 => 1
    | 11, 13 => 1 | 11, 14 => 1
    | 12, 1 => 1 | 12, 2 => -1
    | 13, 7 => 1 | 13, 11 => -1
    | 14, 4 => 1 | 14, 8 => -1
    | 15, 13 => 1 | 15, 14 => -1
    | _, _ => 0

def Q_inv : IntMat :=
  fun j i =>
    let scale : Int := if i = 4 ∨ i = 5 then 4 else if i = 1 ∨ i = 3 then 1 else 2
    scale * Q_mat i j

private theorem intSum_two (f : Nat → Int) : intSum 2 f = f 0 + f 1 := by
  simp [intSum]

private theorem intSum_16 (f : Nat → Int) :
    intSum 16 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
                  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp [intSum]

/-! ### Constant Intertwining Identities (Kernel `decide` in milliseconds) -/

theorem Q_mul_Q_inv : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_mat Q_inv i j = if i = j then 4 else 0 := by
  have h : ∀ i : Fin 16, ∀ j : Fin 16,
      iMatMul 16 Q_mat Q_inv i.1 j.1 = if i.1 = j.1 then 4 else 0 := by decide
  intro i hi j hj; exact h ⟨i, hi⟩ ⟨j, hj⟩

theorem Q_inv_mul_Q : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_inv Q_mat i j = if i = j then 4 else 0 := by
  have h : ∀ i : Fin 16, ∀ j : Fin 16,
      iMatMul 16 Q_inv Q_mat i.1 j.1 = if i.1 = j.1 then 4 else 0 := by decide
  intro i hi j hj; exact h ⟨i, hi⟩ ⟨j, hj⟩

theorem Q_mul_Pi16 : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_mat Pi16 i j = iMatMul 16 PiD Q_mat i j := by
  have h : ∀ i : Fin 16, ∀ j : Fin 16,
      iMatMul 16 Q_mat Pi16 i.1 j.1 = iMatMul 16 PiD Q_mat i.1 j.1 := by decide
  intro i hi j hj; exact h ⟨i, hi⟩ ⟨j, hj⟩

private theorem Q_mul_Lx : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_mat Lx i j = iMatMul 16 Dx Q_mat i j := by
  have h : ∀ i : Fin 16, ∀ j : Fin 16,
      iMatMul 16 Q_mat Lx i.1 j.1 = iMatMul 16 Dx Q_mat i.1 j.1 := by decide
  intro i hi j hj; exact h ⟨i, hi⟩ ⟨j, hj⟩

private theorem Q_mul_Ly : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_mat Ly i j = iMatMul 16 Dy Q_mat i j := by
  have h : ∀ i : Fin 16, ∀ j : Fin 16,
      iMatMul 16 Q_mat Ly i.1 j.1 = iMatMul 16 Dy Q_mat i.1 j.1 := by decide
  intro i hi j hj; exact h ⟨i, hi⟩ ⟨j, hj⟩

private theorem Q_mul_Lz : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_mat Lz i j = iMatMul 16 Dz Q_mat i j := by
  have h : ∀ i : Fin 16, ∀ j : Fin 16,
      iMatMul 16 Q_mat Lz i.1 j.1 = iMatMul 16 Dz Q_mat i.1 j.1 := by decide
  intro i hi j hj; exact h ⟨i, hi⟩ ⟨j, hj⟩

theorem Q_mul_L_closed (u v : Int) : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_mat (L_W_closed u v) i j = iMatMul 16 (D_block u v) Q_mat i j := by
  intro i hi j hj
  unfold iMatMul L_W_closed D_block
  have hL : intSum 16 (fun k => Q_mat i k * (u * u * Lx k j + u * v * Ly k j + v * v * Lz k j)) =
      u * u * iMatMul 16 Q_mat Lx i j + u * v * iMatMul 16 Q_mat Ly i j + v * v * iMatMul 16 Q_mat Lz i j := by
    unfold iMatMul
    rw [intSum_mul_left, intSum_mul_left, intSum_mul_left, ← intSum_add, ← intSum_add]
    apply intSum_congr; intro k _
    rw [Int.mul_add, Int.mul_add]
    have c1 : Q_mat i k * (u * u * Lx k j) = u * u * (Q_mat i k * Lx k j) := by
      rw [← Int.mul_assoc, Int.mul_comm (Q_mat i k) (u * u), Int.mul_assoc]
    have c2 : Q_mat i k * (u * v * Ly k j) = u * v * (Q_mat i k * Ly k j) := by
      rw [← Int.mul_assoc, Int.mul_comm (Q_mat i k) (u * v), Int.mul_assoc]
    have c3 : Q_mat i k * (v * v * Lz k j) = v * v * (Q_mat i k * Lz k j) := by
      rw [← Int.mul_assoc, Int.mul_comm (Q_mat i k) (v * v), Int.mul_assoc]
    rw [c1, c2, c3]
  have hR : intSum 16 (fun k => (u * u * Dx i k + u * v * Dy i k + v * v * Dz i k) * Q_mat k j) =
      u * u * iMatMul 16 Dx Q_mat i j + u * v * iMatMul 16 Dy Q_mat i j + v * v * iMatMul 16 Dz Q_mat i j := by
    unfold iMatMul
    rw [intSum_mul_left, intSum_mul_left, intSum_mul_left, ← intSum_add, ← intSum_add]
    apply intSum_congr; intro k _
    rw [Int.add_mul, Int.add_mul,
        Int.mul_assoc (u * u) (Dx i k) (Q_mat k j),
        Int.mul_assoc (u * v) (Dy i k) (Q_mat k j),
        Int.mul_assoc (v * v) (Dz i k) (Q_mat k j)]
  rw [hL, hR, Q_mul_Lx i hi j hj, Q_mul_Ly i hi j hj, Q_mul_Lz i hi j hj]

/-! ### Exact Entrywise Polynomial Identity `L_W a b = L_W_closed (a*a) (b*b)` -/

private def Sa (a0 a1 : Nat) : IntMat :=
  fun b0 c0 =>
    if a0 = 0 ∧ b0 = 0 ∧ a1 = 0 ∧ c0 = 0 then -1
    else if a0 = 1 ∧ b0 = 0 ∧ a1 = 1 ∧ c0 = 0 then 1
    else 0

private def Sb (a0 a1 : Nat) : IntMat :=
  fun b0 c0 =>
    if a0 = 0 ∧ b0 = 0 ∧ a1 = 1 ∧ c0 = 1 then 1
    else if a0 = 1 ∧ b0 = 1 ∧ a1 = 0 ∧ c0 = 0 then 1
    else 0

private theorem sliceB_int_eq (a b : Int) (a0 a1 b0 c0 : Nat)
    (ha0 : a0 < 2) (ha1 : a1 < 2) (hb0 : b0 < 2) (hc0 : c0 < 2) :
    sliceB_int a b a0 a1 b0 c0 = a * Sa a0 a1 b0 c0 + b * Sb a0 a1 b0 c0 := by
  unfold sliceB_int W_int Sa Sb
  match a0, a1, b0, c0 with
  | 0, 0, 0, 0 | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 0, 1, 1
  | 0, 1, 0, 0 | 0, 1, 0, 1 | 0, 1, 1, 0 | 0, 1, 1, 1
  | 1, 0, 0, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 | 1, 0, 1, 1
  | 1, 1, 0, 0 | 1, 1, 0, 1 | 1, 1, 1, 0 | 1, 1, 1, 1 => simp
  | _ + 2, _, _, _ | _, _ + 2, _, _ | _, _, _ + 2, _ | _, _, _, _ + 2 => omega

private def tr4_const (M0 M1 M2 M3 : IntMat) : Int :=
  iMatTrace 2 (iMatMul 2 (iMatMul 2 M0 M1) (iMatMul 2 M2 M3))

private def Sbit (bit : Nat) (a0 a1 : Nat) : IntMat :=
  if bit = 0 then Sa a0 a1 else Sb a0 a1

private def L_term (t0 t1 t2 t3 : Nat) (i j : Nat) : Int :=
  tr4_const (Sbit t0 (unpack0 2 i) (unpack0 2 j))
            (Sbit t1 (unpack2 2 j) (unpack2 2 i))
            (Sbit t2 (unpack1 2 i) (unpack1 2 j))
            (Sbit t3 (unpack3 2 j) (unpack3 2 i))

private theorem L_coeff_0000 : ∀ i : Fin 16, ∀ j : Fin 16, L_term 0 0 0 0 i.1 j.1 = Lx i.1 j.1 := by decide
private theorem L_coeff_1111 : ∀ i : Fin 16, ∀ j : Fin 16, L_term 1 1 1 1 i.1 j.1 = Lz i.1 j.1 := by decide
private theorem L_coeff_a2b2 : ∀ i : Fin 16, ∀ j : Fin 16,
    L_term 0 0 1 1 i.1 j.1 + L_term 0 1 0 1 i.1 j.1 + L_term 0 1 1 0 i.1 j.1 +
    L_term 1 0 0 1 i.1 j.1 + L_term 1 0 1 0 i.1 j.1 + L_term 1 1 0 0 i.1 j.1 = Ly i.1 j.1 := by decide
private theorem L_coeff_a3b : ∀ i : Fin 16, ∀ j : Fin 16,
    L_term 0 0 0 1 i.1 j.1 + L_term 0 0 1 0 i.1 j.1 +
    L_term 0 1 0 0 i.1 j.1 + L_term 1 0 0 0 i.1 j.1 = 0 := by decide
private theorem L_coeff_ab3 : ∀ i : Fin 16, ∀ j : Fin 16,
    L_term 0 1 1 1 i.1 j.1 + L_term 1 0 1 1 i.1 j.1 +
    L_term 1 1 0 1 i.1 j.1 + L_term 1 1 1 0 i.1 j.1 = 0 := by decide

private theorem tr4_expand (a b : Int) (A0 B0 A1 B1 A2 B2 A3 B3 : IntMat) :
    tr4_const (fun r s => a * A0 r s + b * B0 r s)
              (fun r s => a * A1 r s + b * B1 r s)
              (fun r s => a * A2 r s + b * B2 r s)
              (fun r s => a * A3 r s + b * B3 r s) =
    (a * a) * (a * a) * tr4_const A0 A1 A2 A3
    + (a * a) * (a * b) * (tr4_const A0 A1 A2 B3 + tr4_const A0 A1 B2 A3 + tr4_const A0 B1 A2 A3 + tr4_const B0 A1 A2 A3)
    + (a * a) * (b * b) * (tr4_const A0 A1 B2 B3 + tr4_const A0 B1 A2 B3 + tr4_const A0 B1 B2 A3 +
                           tr4_const B0 A1 A2 B3 + tr4_const B0 A1 B2 A3 + tr4_const B0 B1 A2 A3)
    + (a * b) * (b * b) * (tr4_const A0 B1 B2 B3 + tr4_const B0 A1 B2 B3 + tr4_const B0 B1 A2 B3 + tr4_const B0 B1 B2 A3)
    + (b * b) * (b * b) * tr4_const B0 B1 B2 B3 := by
  have lin0 : ∀ (X Y : IntMat) (M1 M2 M3 : IntMat) (c d : Int),
      tr4_const (fun r s => c * X r s + d * Y r s) M1 M2 M3 =
      c * tr4_const X M1 M2 M3 + d * tr4_const Y M1 M2 M3 := by
    intro X Y M1 M2 M3 c d
    unfold tr4_const iMatTrace iMatMul
    simp only [intSum_two, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  have lin1 : ∀ (M0 X Y M2 M3 : IntMat) (c d : Int),
      tr4_const M0 (fun r s => c * X r s + d * Y r s) M2 M3 =
      c * tr4_const M0 X M2 M3 + d * tr4_const M0 Y M2 M3 := by
    intro M0 X Y M2 M3 c d
    unfold tr4_const iMatTrace iMatMul
    simp only [intSum_two, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]; omega
  have lin2 : ∀ (M0 M1 X Y M3 : IntMat) (c d : Int),
      tr4_const M0 M1 (fun r s => c * X r s + d * Y r s) M3 =
      c * tr4_const M0 M1 X M3 + d * tr4_const M0 M1 Y M3 := by
    intro M0 M1 X Y M3 c d
    unfold tr4_const iMatTrace iMatMul
    simp only [intSum_two, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]; omega
  have lin3 : ∀ (M0 M1 M2 X Y : IntMat) (c d : Int),
      tr4_const M0 M1 M2 (fun r s => c * X r s + d * Y r s) =
      c * tr4_const M0 M1 M2 X + d * tr4_const M0 M1 M2 Y := by
    intro M0 M1 M2 X Y c d
    unfold tr4_const iMatTrace iMatMul
    simp only [intSum_two, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]; omega
  rw [lin0, lin1, lin1, lin2, lin2, lin2, lin2,
      lin3, lin3, lin3, lin3, lin3, lin3, lin3, lin3]
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
  omega

theorem L_W_eq_closed (a b : Int) : ∀ i < 16, ∀ j < 16,
    L_W a b i j = L_W_closed (a * a) (b * b) i j := by
  intro i hi j hj
  have hi4 : i < dim4 2 := hi
  have hj4 : j < dim4 2 := hj
  rcases unpack_lt hi4 with ⟨hi0, hi1, hi2, hi3⟩
  rcases unpack_lt hj4 with ⟨hj0, hj1, hj2, hj3⟩
  have hL : L_W a b i j =
      tr4_const (fun r s => a * Sa (unpack0 2 i) (unpack0 2 j) r s + b * Sb (unpack0 2 i) (unpack0 2 j) r s)
                (fun r s => a * Sa (unpack2 2 j) (unpack2 2 i) r s + b * Sb (unpack2 2 j) (unpack2 2 i) r s)
                (fun r s => a * Sa (unpack1 2 i) (unpack1 2 j) r s + b * Sb (unpack1 2 i) (unpack1 2 j) r s)
                (fun r s => a * Sa (unpack3 2 j) (unpack3 2 i) r s + b * Sb (unpack3 2 j) (unpack3 2 i) r s) := by
    unfold L_W tr4_const iMatTrace iMatMul
    simp only [intSum_two,
               sliceB_int_eq a b _ _ 0 0, sliceB_int_eq a b _ _ 0 1,
               sliceB_int_eq a b _ _ 1 0, sliceB_int_eq a b _ _ 1 1,
               hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3,
               show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega]
  rw [hL, tr4_expand]
  have c0 := L_coeff_0000 ⟨i, hi⟩ ⟨j, hj⟩
  have c1 := L_coeff_1111 ⟨i, hi⟩ ⟨j, hj⟩
  have c2 := L_coeff_a2b2 ⟨i, hi⟩ ⟨j, hj⟩
  have c3 := L_coeff_a3b ⟨i, hi⟩ ⟨j, hj⟩
  have c4 := L_coeff_ab3 ⟨i, hi⟩ ⟨j, hj⟩
  unfold L_term Sbit at c0 c1 c2 c3 c4
  simp only [ite_true, show (1 : Nat) ≠ 0 by omega, ite_false] at c0 c1 c2 c3 c4
  rw [c0, c1, c2, c3, c4]
  unfold L_W_closed
  simp only [Int.mul_zero, Int.add_zero]

theorem Q_mul_L_W_pow (a b : Int) (k : Nat) : ∀ i < 16, ∀ j < 16,
    iMatMul 16 Q_mat (iMatPowPos 16 (L_W a b) k) i j =
    iMatMul 16 (iMatPowPos 16 (D_block (a * a) (b * b)) k) Q_mat i j := by
  induction k with
  | zero =>
    intro i hi j hj
    unfold iMatPowPos
    have h1 : iMatMul 16 Q_mat (L_W a b) i j = iMatMul 16 Q_mat (L_W_closed (a * a) (b * b)) i j := by
      unfold iMatMul; apply intSum_congr; intro r hr; rw [L_W_eq_closed a b r hr j hj]
    rw [h1]
    exact Q_mul_L_closed (a * a) (b * b) i hi j hj
  | succ k ih =>
    intro i hi j hj
    unfold iMatPowPos
    rw [← iMatMul_assoc]
    have h1 : iMatMul 16 (iMatMul 16 Q_mat (iMatPowPos 16 (L_W a b) k)) (L_W a b) i j =
        iMatMul 16 (iMatMul 16 (iMatPowPos 16 (D_block (a * a) (b * b)) k) Q_mat) (L_W a b) i j := by
      change intSum 16 (fun r => iMatMul 16 Q_mat (iMatPowPos 16 (L_W a b) k) i r * L_W a b r j) =
             intSum 16 (fun r => iMatMul 16 (iMatPowPos 16 (D_block (a * a) (b * b)) k) Q_mat i r * L_W a b r j)
      apply intSum_congr; intro r hr; rw [ih i hi r hr]
    rw [h1, iMatMul_assoc]
    have h2 : iMatMul 16 (iMatPowPos 16 (D_block (a * a) (b * b)) k) (iMatMul 16 Q_mat (L_W a b)) i j =
        iMatMul 16 (iMatPowPos 16 (D_block (a * a) (b * b)) k) (iMatMul 16 (D_block (a * a) (b * b)) Q_mat) i j := by
      change intSum 16 (fun r => iMatPowPos 16 (D_block (a * a) (b * b)) k i r * iMatMul 16 Q_mat (L_W a b) r j) =
             intSum 16 (fun r => iMatPowPos 16 (D_block (a * a) (b * b)) k i r * iMatMul 16 (D_block (a * a) (b * b)) Q_mat r j)
      apply intSum_congr; intro r hr
      have hsub : iMatMul 16 Q_mat (L_W a b) r j = iMatMul 16 (D_block (a * a) (b * b)) Q_mat r j := by
        have h' : iMatMul 16 Q_mat (L_W a b) r j = iMatMul 16 Q_mat (L_W_closed (a * a) (b * b)) r j := by
          unfold iMatMul; apply intSum_congr; intro t ht; rw [L_W_eq_closed a b t ht j hj]
        rw [h']; exact Q_mul_L_closed (a * a) (b * b) r hr j hj
      rw [hsub]
    rw [h2, ← iMatMul_assoc]

/-! ### Block-Diagonal Power Formula for `D_block u v` -/

def block2 (M : Mat2) (r c : Nat) : Int :=
  match r, c with
  | 0, 0 => M.a | 0, 1 => M.b | 1, 0 => M.c | 1, 1 => M.d | _, _ => 0

private theorem block2_mul_step (M : Mat2) (k a b : Nat) (ha : a < 2) (hb : b < 2) :
    block2 (M.powPos k) a 0 * block2 M 0 b + block2 (M.powPos k) a 1 * block2 M 1 b =
    block2 (M.powPos (k + 1)) a b := by
  match a, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
  | _ + 2, _ | _, _ + 2 => omega

def D_pow_closed (u v : Int) (k : Nat) (i j : Nat) : Int :=
  if i < 2 then if j < 2 then block2 ((As u v).powPos k) i j else 0
  else if i < 4 then if 2 ≤ j ∧ j < 4 then block2 ((Aa u v).powPos k) (i - 2) (j - 2) else 0
  else if i < 8 then if i = j then (u * u) ^ (k + 1) else 0
  else if i < 10 then if 8 ≤ j ∧ j < 10 then block2 ((Bp u v).powPos k) (i - 8) (j - 8) else 0
  else if i < 12 then if 10 ≤ j ∧ j < 12 then block2 ((Bp u v).powPos k) (i - 10) (j - 10) else 0
  else if i < 14 then if 12 ≤ j ∧ j < 14 then block2 ((Bm u v).powPos k) (i - 12) (j - 12) else 0
  else if i < 16 then if 14 ≤ j ∧ j < 16 then block2 ((Bm u v).powPos k) (i - 14) (j - 14) else 0
  else 0

private theorem intSum16_pair (f : Nat → Int) (a b : Nat) (ha : a < 16) (hb : b < 16) (hab : a ≠ b)
    (h0 : ∀ k < 16, k ≠ a → k ≠ b → f k = 0) :
    intSum 16 f = f a + f b := by
  have hsplit : intSum 16 f =
      intSum 16 (fun k => (if k = a then f k else 0) + (if k = b then f k else 0)) := by
    apply intSum_congr; intro k hk
    by_cases hka : k = a
    · subst hka; simp [hab]
    · by_cases hkb : k = b
      · subst hkb; simp [hka]
      · simp [hka, hkb, h0 k hk hka hkb]
  rw [hsplit, intSum_add, intSum_ite_eq 16 a ha, intSum_ite_eq 16 b hb]

private theorem intSum16_single (f : Nat → Int) (a : Nat) (ha : a < 16)
    (h0 : ∀ k < 16, k ≠ a → f k = 0) :
    intSum 16 f = f a := by
  have hsplit : intSum 16 f = intSum 16 (fun k => if k = a then f k else 0) := by
    apply intSum_congr; intro k hk
    by_cases hka : k = a
    · subst hka; simp
    · simp [hka, h0 k hk hka]
  rw [hsplit, intSum_ite_eq 16 a ha]

private def D_basis_x (i j : Nat) : Int :=
  if i < 2 then if j < 2 then block2 ⟨1, 0, 0, 1⟩ i j else 0
  else if i < 4 then if 2 ≤ j ∧ j < 4 then block2 ⟨1, 0, 0, 1⟩ (i - 2) (j - 2) else 0
  else if i < 8 then if i = j then 1 else 0
  else if i < 10 then if 8 ≤ j ∧ j < 10 then block2 ⟨-1, 0, 0, -1⟩ (i - 8) (j - 8) else 0
  else if i < 12 then if 10 ≤ j ∧ j < 12 then block2 ⟨-1, 0, 0, -1⟩ (i - 10) (j - 10) else 0
  else if i < 14 then if 12 ≤ j ∧ j < 14 then block2 ⟨-1, 0, 0, -1⟩ (i - 12) (j - 12) else 0
  else if i < 16 then if 14 ≤ j ∧ j < 16 then block2 ⟨-1, 0, 0, -1⟩ (i - 14) (j - 14) else 0
  else 0

private def D_basis_y (i j : Nat) : Int :=
  if i < 2 then if j < 2 then block2 ⟨0, 1, 2, 0⟩ i j else 0
  else if i < 4 then if 2 ≤ j ∧ j < 4 then block2 ⟨0, 1, -2, 0⟩ (i - 2) (j - 2) else 0
  else if i < 8 then 0
  else if i < 10 then if 8 ≤ j ∧ j < 10 then block2 ⟨0, -1, -1, 0⟩ (i - 8) (j - 8) else 0
  else if i < 12 then if 10 ≤ j ∧ j < 12 then block2 ⟨0, -1, -1, 0⟩ (i - 10) (j - 10) else 0
  else if i < 14 then if 12 ≤ j ∧ j < 14 then block2 ⟨0, 1, -1, 0⟩ (i - 12) (j - 12) else 0
  else if i < 16 then if 14 ≤ j ∧ j < 16 then block2 ⟨0, 1, -1, 0⟩ (i - 14) (j - 14) else 0
  else 0

private def D_basis_z (i j : Nat) : Int :=
  if i < 2 then if j < 2 then block2 ⟨1, 0, 0, 0⟩ i j else 0
  else if i < 4 then if 2 ≤ j ∧ j < 4 then block2 ⟨-1, 0, 0, 0⟩ (i - 2) (j - 2) else 0
  else 0

private theorem Dx_eq_basis : ∀ i : Fin 16, ∀ j : Fin 16, Dx i.1 j.1 = D_basis_x i.1 j.1 := by decide
private theorem Dy_eq_basis : ∀ i : Fin 16, ∀ j : Fin 16, Dy i.1 j.1 = D_basis_y i.1 j.1 := by decide
private theorem Dz_eq_basis : ∀ i : Fin 16, ∀ j : Fin 16, Dz i.1 j.1 = D_basis_z i.1 j.1 := by decide

private theorem D_block_eq_D_pow_0 (u v : Int) : ∀ r < 16, ∀ s < 16,
    D_block u v r s = D_pow_closed u v 0 r s := by
  intro r hr s hs
  unfold D_block
  rw [Dx_eq_basis ⟨r, hr⟩ ⟨s, hs⟩, Dy_eq_basis ⟨r, hr⟩ ⟨s, hs⟩, Dz_eq_basis ⟨r, hr⟩ ⟨s, hs⟩]
  unfold D_basis_x D_basis_y D_basis_z D_pow_closed As Aa Bp Bm Mat2.powPos
  rw [show (0 : Nat) + 1 = 1 from rfl, Int.pow_one]
  by_cases h2 : r < 2
  · simp only [h2, ite_true]; split
    · match r, s with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp only [block2]; omega | _ + 2, _ | _, _ + 2 => omega
    · simp
  · by_cases h4 : r < 4
    · simp only [h2, h4, ite_false, ite_true]; split
      · have h0 : r - 2 < 2 := by omega
        have h1 : s - 2 < 2 := by omega
        match hrm : r - 2, hsm : s - 2 with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp only [block2]; omega | _ + 2, _ | _, _ + 2 => omega
      · simp
    · by_cases h8 : r < 8
      · simp only [h2, h4, h8, ite_false, ite_true]; split <;> simp
      · by_cases h10 : r < 10
        · simp only [h2, h4, h8, h10, ite_false, ite_true]; split
          · have h0 : r - 8 < 2 := by omega
            have h1 : s - 8 < 2 := by omega
            match hrm : r - 8, hsm : s - 8 with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp only [block2]; omega | _ + 2, _ | _, _ + 2 => omega
          · simp
        · by_cases h12 : r < 12
          · simp only [h2, h4, h8, h10, h12, ite_false, ite_true]; split
            · have h0 : r - 10 < 2 := by omega
              have h1 : s - 10 < 2 := by omega
              match hrm : r - 10, hsm : s - 10 with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp only [block2]; omega | _ + 2, _ | _, _ + 2 => omega
            · simp
          · by_cases h14 : r < 14
            · simp only [h2, h4, h8, h10, h12, h14, ite_false, ite_true]; split
              · have h0 : r - 12 < 2 := by omega
                have h1 : s - 12 < 2 := by omega
                match hrm : r - 12, hsm : s - 12 with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp only [block2]; omega | _ + 2, _ | _, _ + 2 => omega
              · simp
            · simp only [h2, h4, h8, h10, h12, h14, hr, ite_false, ite_true]; split
              · have h0 : r - 14 < 2 := by omega
                have h1 : s - 14 < 2 := by omega
                match hrm : r - 14, hsm : s - 14 with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp only [block2]; omega | _ + 2, _ | _, _ + 2 => omega
              · simp

private theorem D_pow_closed_step_pair (u v : Int) (k : Nat) (a b : Nat) (ha : a < 16) (hb : b < 16) (hab : a ≠ b)
    (i j : Nat) (h0 : ∀ r < 16, r ≠ a → r ≠ b → D_pow_closed u v k i r = 0) :
    iMatMul 16 (D_pow_closed u v k) (D_pow_closed u v 0) i j =
    D_pow_closed u v k i a * D_pow_closed u v 0 a j +
    D_pow_closed u v k i b * D_pow_closed u v 0 b j := by
  unfold iMatMul
  exact intSum16_pair _ a b ha hb hab (fun r hr hna hnb => by rw [h0 r hr hna hnb, Int.zero_mul])

private theorem D_pow_closed_step_single (u v : Int) (k : Nat) (a : Nat) (ha : a < 16)
    (i j : Nat) (h0 : ∀ r < 16, r ≠ a → D_pow_closed u v k i r = 0) :
    iMatMul 16 (D_pow_closed u v k) (D_pow_closed u v 0) i j =
    D_pow_closed u v k i a * D_pow_closed u v 0 a j := by
  unfold iMatMul
  exact intSum16_single _ a ha (fun r hr hna => by rw [h0 r hr hna, Int.zero_mul])

private theorem D_pow_closed_step (u v : Int) (k : Nat) : ∀ i < 16, ∀ j < 16,
    iMatMul 16 (D_pow_closed u v k) (D_pow_closed u v 0) i j = D_pow_closed u v (k + 1) i j := by
  intro i hi j hj
  by_cases h2 : i < 2
  · rw [D_pow_closed_step_pair u v k 0 1 (by omega) (by omega) (by omega) i j
        (fun r _ h0 h1 => by unfold D_pow_closed; simp [h2]; intro hr; omega)]
    unfold D_pow_closed
    by_cases hj2 : j < 2
    · simp only [h2, hj2, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ite_true]
      exact block2_mul_step (As u v) k i j h2 hj2
    · simp [h2, hj2]
  · by_cases h4 : i < 4
    · rw [D_pow_closed_step_pair u v k 2 3 (by omega) (by omega) (by omega) i j
          (fun r _ h0 h1 => by unfold D_pow_closed; simp [h2, h4]; intro hr1 hr2; omega)]
      unfold D_pow_closed
      by_cases hj4 : 2 ≤ j ∧ j < 4
      · simp only [h2, h4, hj4, show ¬ (2 : Nat) < 2 by omega, show (2 : Nat) < 4 by omega,
                   show ¬ (3 : Nat) < 2 by omega, show (3 : Nat) < 4 by omega,
                   ite_false, ite_true, and_self]
        exact block2_mul_step (Aa u v) k (i - 2) (j - 2) (by omega) (by omega)
      · simp [h2, h4, hj4]
    · by_cases h8 : i < 8
      · rw [D_pow_closed_step_single u v k i hi i j
            (fun r _ hr => by unfold D_pow_closed; simp [h2, h4, h8]; intro heq; exact absurd heq.symm hr)]
        unfold D_pow_closed
        by_cases hij : i = j
        · subst hij
          simp only [h2, h4, h8, ite_false, ite_true, Int.pow_succ, Int.pow_zero, Int.one_mul]
        · simp [h2, h4, h8, hij]
      · by_cases h10 : i < 10
        · rw [D_pow_closed_step_pair u v k 8 9 (by omega) (by omega) (by omega) i j
              (fun r _ h0 h1 => by unfold D_pow_closed; simp [h2, h4, h8, h10]; intro hr1 hr2; omega)]
          unfold D_pow_closed
          by_cases hj10 : 8 ≤ j ∧ j < 10
          · simp only [h2, h4, h8, h10, hj10,
                       show ¬ (8 : Nat) < 2 by omega, show ¬ (8 : Nat) < 4 by omega, show ¬ (8 : Nat) < 8 by omega, show (8 : Nat) < 10 by omega,
                       show ¬ (9 : Nat) < 2 by omega, show ¬ (9 : Nat) < 4 by omega, show ¬ (9 : Nat) < 8 by omega, show (9 : Nat) < 10 by omega,
                       ite_false, ite_true, and_self]
            exact block2_mul_step (Bp u v) k (i - 8) (j - 8) (by omega) (by omega)
          · simp [h2, h4, h8, h10, hj10]
        · by_cases h12 : i < 12
          · rw [D_pow_closed_step_pair u v k 10 11 (by omega) (by omega) (by omega) i j
                (fun r _ h0 h1 => by unfold D_pow_closed; simp [h2, h4, h8, h10, h12]; intro hr1 hr2; omega)]
            unfold D_pow_closed
            by_cases hj12 : 10 ≤ j ∧ j < 12
            · simp only [h2, h4, h8, h10, h12, hj12,
                         show ¬ (10 : Nat) < 2 by omega, show ¬ (10 : Nat) < 4 by omega, show ¬ (10 : Nat) < 8 by omega, show ¬ (10 : Nat) < 10 by omega, show (10 : Nat) < 12 by omega,
                         show ¬ (11 : Nat) < 2 by omega, show ¬ (11 : Nat) < 4 by omega, show ¬ (11 : Nat) < 8 by omega, show ¬ (11 : Nat) < 10 by omega, show (11 : Nat) < 12 by omega,
                         ite_false, ite_true, and_self]
              exact block2_mul_step (Bp u v) k (i - 10) (j - 10) (by omega) (by omega)
            · simp [h2, h4, h8, h10, h12, hj12]
          · by_cases h14 : i < 14
            · rw [D_pow_closed_step_pair u v k 12 13 (by omega) (by omega) (by omega) i j
                  (fun r _ h0 h1 => by unfold D_pow_closed; simp [h2, h4, h8, h10, h12, h14]; intro hr1 hr2; omega)]
              unfold D_pow_closed
              by_cases hj14 : 12 ≤ j ∧ j < 14
              · simp only [h2, h4, h8, h10, h12, h14, hj14,
                           show ¬ (12 : Nat) < 2 by omega, show ¬ (12 : Nat) < 4 by omega, show ¬ (12 : Nat) < 8 by omega, show ¬ (12 : Nat) < 10 by omega, show ¬ (12 : Nat) < 12 by omega, show (12 : Nat) < 14 by omega,
                           show ¬ (13 : Nat) < 2 by omega, show ¬ (13 : Nat) < 4 by omega, show ¬ (13 : Nat) < 8 by omega, show ¬ (13 : Nat) < 10 by omega, show ¬ (13 : Nat) < 12 by omega, show (13 : Nat) < 14 by omega,
                           ite_false, ite_true, and_self]
                exact block2_mul_step (Bm u v) k (i - 12) (j - 12) (by omega) (by omega)
              · simp [h2, h4, h8, h10, h12, h14, hj14]
            · rw [D_pow_closed_step_pair u v k 14 15 (by omega) (by omega) (by omega) i j
                  (fun r _ h0 h1 => by unfold D_pow_closed; simp [h2, h4, h8, h10, h12, h14, hi]; intro hr1 hr2; omega)]
              unfold D_pow_closed
              by_cases hj16 : 14 ≤ j ∧ j < 16
              · simp only [h2, h4, h8, h10, h12, h14, hi, hj16,
                           show ¬ (14 : Nat) < 2 by omega, show ¬ (14 : Nat) < 4 by omega, show ¬ (14 : Nat) < 8 by omega, show ¬ (14 : Nat) < 10 by omega, show ¬ (14 : Nat) < 12 by omega, show ¬ (14 : Nat) < 14 by omega, show (14 : Nat) < 16 by omega,
                           show ¬ (15 : Nat) < 2 by omega, show ¬ (15 : Nat) < 4 by omega, show ¬ (15 : Nat) < 8 by omega, show ¬ (15 : Nat) < 10 by omega, show ¬ (15 : Nat) < 12 by omega, show ¬ (15 : Nat) < 14 by omega, show (15 : Nat) < 16 by omega,
                           ite_false, ite_true, and_self]
                exact block2_mul_step (Bm u v) k (i - 14) (j - 14) (by omega) (by omega)
              · simp [h2, h4, h8, h10, h12, h14, hi, hj16]

theorem D_block_pow_eq (u v : Int) (k : Nat) : ∀ i < 16, ∀ j < 16,
    iMatPowPos 16 (D_block u v) k i j = D_pow_closed u v k i j := by
  induction k with
  | zero => exact D_block_eq_D_pow_0 u v
  | succ k ih =>
    intro i hi j hj
    unfold iMatPowPos
    have h1 : iMatMul 16 (iMatPowPos 16 (D_block u v) k) (D_block u v) i j =
        iMatMul 16 (D_pow_closed u v k) (D_pow_closed u v 0) i j := by
      unfold iMatMul
      apply intSum_congr; intro r hr
      rw [ih i hi r hr, D_block_eq_D_pow_0 u v r hr j hj]
    rw [h1]
    exact D_pow_closed_step u v k i hi j hj

theorem trace_PiD_D_pow (u v : Int) (k : Nat) :
    iMatTrace 16 (iMatMul 16 PiD (iMatPowPos 16 (D_block u v) k)) = P_val (k + 1) u v := by
  have hdiag : ∀ i < 16, iMatMul 16 PiD (iMatPowPos 16 (D_block u v) k) i i =
      PiD i i * D_pow_closed u v k i i := by
    intro i hi
    unfold iMatMul
    rw [intSum16_single _ i hi (fun r hr hri => by
      have hne : i ≠ r := fun h => hri h.symm
      simp [PiD, hne])]
    rw [D_block_pow_eq u v k i hi i hi]
  unfold iMatTrace
  rw [intSum_congr hdiag, intSum_16]
  simp [PiD, D_pow_closed, block2, P_val, Mat2.pow_succ_eq_powPos, Mat2.trace]
  omega

/-- **Theorem 2A**: Exact 4-block `2×2` trace reduction for `W(a, b)` for all `a, b : Int` and `m = k + 1 ≥ 1`. -/
theorem W_four_block_trace (a b : Int) (k : Nat) :
    iMatTrace 16 (iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k)) = P_val (k + 1) (a * a) (b * b) := by
  have h4 : 4 * iMatTrace 16 (iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k)) =
      4 * P_val (k + 1) (a * a) (b * b) := by
    rw [← trace_PiD_D_pow (a * a) (b * b) k]
    have hL : 4 * iMatTrace 16 (iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k)) =
        iMatTrace 16 (iMatMul 16 (iMatMul 16 Q_inv Q_mat) (iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k))) := by
      unfold iMatTrace
      rw [intSum_mul_left]
      apply intSum_congr; intro i hi
      change 4 * _ = intSum 16 (fun r => iMatMul 16 Q_inv Q_mat i r * iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k) r i)
      rw [intSum16_single _ i hi (fun r hr hri => by
        have hne : i ≠ r := fun h => hri h.symm
        rw [Q_inv_mul_Q i hi r hr]; simp [hne])]
      rw [Q_inv_mul_Q i hi i hi]; simp
    have hR : 4 * iMatTrace 16 (iMatMul 16 PiD (iMatPowPos 16 (D_block (a * a) (b * b)) k)) =
        iMatTrace 16 (iMatMul 16 (iMatMul 16 PiD (iMatPowPos 16 (D_block (a * a) (b * b)) k)) (iMatMul 16 Q_mat Q_inv)) := by
      unfold iMatTrace
      rw [intSum_mul_left]
      apply intSum_congr; intro i hi
      change 4 * _ = intSum 16 (fun r => iMatMul 16 PiD (iMatPowPos 16 (D_block (a * a) (b * b)) k) i r * iMatMul 16 Q_mat Q_inv r i)
      rw [intSum16_single _ i hi (fun r hr hri => by
        rw [Q_mul_Q_inv r hr i hi]; simp [hri])]
      rw [Q_mul_Q_inv i hi i hi]; simp [Int.mul_comm]
    rw [hL, hR]
    calc iMatTrace 16 (iMatMul 16 (iMatMul 16 Q_inv Q_mat) (iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k)))
        = iMatTrace 16 (iMatMul 16 Q_inv (iMatMul 16 Q_mat (iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k)))) := by
            apply iMatTrace_congr; intro i _; exact iMatMul_assoc 16 16 Q_inv Q_mat _ i i
      _ = iMatTrace 16 (iMatMul 16 (iMatMul 16 Q_mat (iMatMul 16 Pi16 (iMatPowPos 16 (L_W a b) k))) Q_inv) :=
            iMatTrace_mul_comm 16 16 _ _
      _ = iMatTrace 16 (iMatMul 16 (iMatMul 16 (iMatMul 16 Q_mat Pi16) (iMatPowPos 16 (L_W a b) k)) Q_inv) := by
            apply iMatTrace_congr; intro i _
            exact iMatMul_congr_left (fun r s _ => (iMatMul_assoc 16 16 Q_mat Pi16 _ r s).symm) i i
      _ = iMatTrace 16 (iMatMul 16 (iMatMul 16 (iMatMul 16 PiD Q_mat) (iMatPowPos 16 (L_W a b) k)) Q_inv) := by
            apply iMatTrace_congr; intro i hi
            unfold iMatMul
            apply intSum_congr; intro s _
            have hinner : intSum 16 (fun r => iMatMul 16 Q_mat Pi16 i r * iMatPowPos 16 (L_W a b) k r s) =
                intSum 16 (fun r => iMatMul 16 PiD Q_mat i r * iMatPowPos 16 (L_W a b) k r s) := by
              apply intSum_congr; intro r hr; rw [Q_mul_Pi16 i hi r hr]
            exact congrArg (· * Q_inv s i) hinner
      _ = iMatTrace 16 (iMatMul 16 (iMatMul 16 PiD (iMatMul 16 Q_mat (iMatPowPos 16 (L_W a b) k))) Q_inv) := by
            apply iMatTrace_congr; intro i _
            exact iMatMul_congr_left (fun r s _ => iMatMul_assoc 16 16 PiD Q_mat _ r s) i i
      _ = iMatTrace 16 (iMatMul 16 (iMatMul 16 PiD (iMatMul 16 (iMatPowPos 16 (D_block (a * a) (b * b)) k) Q_mat)) Q_inv) := by
            apply iMatTrace_congr; intro i _
            unfold iMatMul
            apply intSum_congr; intro s hs
            have hinner : intSum 16 (fun r => PiD i r * iMatMul 16 Q_mat (iMatPowPos 16 (L_W a b) k) r s) =
                intSum 16 (fun r => PiD i r * iMatMul 16 (iMatPowPos 16 (D_block (a * a) (b * b)) k) Q_mat r s) := by
              apply intSum_congr; intro r hr; rw [Q_mul_L_W_pow a b k r hr s hs]
            exact congrArg (· * Q_inv s i) hinner
      _ = iMatTrace 16 (iMatMul 16 (iMatMul 16 (iMatMul 16 PiD (iMatPowPos 16 (D_block (a * a) (b * b)) k)) Q_mat) Q_inv) := by
            apply iMatTrace_congr; intro i _
            exact iMatMul_congr_left (fun r s _ => (iMatMul_assoc 16 16 PiD _ Q_mat r s).symm) i i
      _ = iMatTrace 16 (iMatMul 16 (iMatMul 16 PiD (iMatPowPos 16 (D_block (a * a) (b * b)) k)) (iMatMul 16 Q_mat Q_inv)) := by
            apply iMatTrace_congr; intro i _; exact iMatMul_assoc 16 16 _ Q_mat Q_inv i i
  omega

/-! ### Bridge from `IntMat` to `GInt` `Z_dic` & Theorem 2C (`m = 3`) -/

theorem lift_iMatMul (n : Nat) (A B : IntMat) (i j : Nat) :
    matMul n (fun r s => GInt.ofInt (A r s)) (fun r s => GInt.ofInt (B r s)) i j =
    GInt.ofInt (iMatMul n A B i j) := by
  unfold matMul iMatMul
  rw [← gSum_ofInt]
  apply gSum_congr; intro k _
  exact (GInt.ofInt_mul _ _).symm

theorem transferL_W_eq_ofInt (a b : Int) (i j : Nat) :
    transferL 2 2 (W_GInt a b) i j = GInt.ofInt (L_W a b i j) := by
  unfold transferL L_W matTrace iMatTrace
  rw [← gSum_ofInt]
  apply gSum_congr; intro k _
  have h1 : ∀ r s, matMul 2 (sliceB 2 (W_GInt a b) (unpack0 2 i) (unpack0 2 j))
                            (sliceB 2 (W_GInt a b) (unpack2 2 j) (unpack2 2 i)) r s =
      GInt.ofInt (iMatMul 2 (sliceB_int a b (unpack0 2 i) (unpack0 2 j))
                            (sliceB_int a b (unpack2 2 j) (unpack2 2 i)) r s) :=
    fun r s => lift_iMatMul 2 _ _ r s
  have h2 : ∀ r s, matMul 2 (sliceB 2 (W_GInt a b) (unpack1 2 i) (unpack1 2 j))
                            (sliceB 2 (W_GInt a b) (unpack3 2 j) (unpack3 2 i)) r s =
      GInt.ofInt (iMatMul 2 (sliceB_int a b (unpack1 2 i) (unpack1 2 j))
                            (sliceB_int a b (unpack3 2 j) (unpack3 2 i)) r s) :=
    fun r s => lift_iMatMul 2 _ _ r s
  change matMul 2 _ _ k k = GInt.ofInt (iMatMul 2 _ _ k k)
  have h3 : matMul 2 (matMul 2 (sliceB 2 (W_GInt a b) (unpack0 2 i) (unpack0 2 j))
                               (sliceB 2 (W_GInt a b) (unpack2 2 j) (unpack2 2 i)))
                     (matMul 2 (sliceB 2 (W_GInt a b) (unpack1 2 i) (unpack1 2 j))
                               (sliceB 2 (W_GInt a b) (unpack3 2 j) (unpack3 2 i))) k k =
      matMul 2 (fun r s => GInt.ofInt (iMatMul 2 (sliceB_int a b (unpack0 2 i) (unpack0 2 j))
                                                 (sliceB_int a b (unpack2 2 j) (unpack2 2 i)) r s))
               (fun r s => GInt.ofInt (iMatMul 2 (sliceB_int a b (unpack1 2 i) (unpack1 2 j))
                                                 (sliceB_int a b (unpack3 2 j) (unpack3 2 i)) r s)) k k := by
    change gSum 2 (fun r => matMul 2 (sliceB 2 (W_GInt a b) (unpack0 2 i) (unpack0 2 j))
                                     (sliceB 2 (W_GInt a b) (unpack2 2 j) (unpack2 2 i)) k r *
                            matMul 2 (sliceB 2 (W_GInt a b) (unpack1 2 i) (unpack1 2 j))
                                     (sliceB 2 (W_GInt a b) (unpack3 2 j) (unpack3 2 i)) r k) = _
    apply gSum_congr; intro r _; exact (congrArg (· * _) (h1 k r)).trans (congrArg (_ * ·) (h2 r k))
  rw [h3, lift_iMatMul]

theorem matPowPos_W_eq_ofInt (a b : Int) (k : Nat) (i j : Nat) :
    matPowPos 16 (transferL 2 2 (W_GInt a b)) k i j = GInt.ofInt (iMatPowPos 16 (L_W a b) k i j) := by
  induction k generalizing i j with
  | zero => exact transferL_W_eq_ofInt a b i j
  | succ k ih =>
    unfold matPowPos iMatPowPos
    have h1 : matMul 16 (matPowPos 16 (transferL 2 2 (W_GInt a b)) k) (transferL 2 2 (W_GInt a b)) i j =
        matMul 16 (fun r s => GInt.ofInt (iMatPowPos 16 (L_W a b) k r s))
                  (fun r s => GInt.ofInt (L_W a b r s)) i j := by
      unfold matMul; apply gSum_congr; intro r _
      rw [ih i r, transferL_W_eq_ofInt a b r j]
    rw [h1, lift_iMatMul]

/-- Full bridge: `Z_{Dic_{k+1}}(W(a,b); r, s, 1) = P_{k+1}(a^2, b^2)` for all `a, b : Int` and `k : Nat`. -/
theorem Z_dic_W_eq_P_val (a b : Int) (k : Nat) :
    Z_dic 2 2 (k + 1) (W_GInt a b) = GInt.ofInt (P_val (k + 1) (a * a) (b * b)) := by
  rw [Z_dic_eq_trace_Pi_pow (W_GInt_hermitian a b) k]
  rw [← W_four_block_trace a b k]
  have hdim : dim4 2 = 16 := rfl
  rw [hdim]
  unfold matTrace iMatTrace Pi_swap permMat Pi16
  rw [← gSum_ofInt]
  apply gSum_congr; intro i _
  have hPi : ∀ r s, (if s = piSwapIdx 2 r then (1 : GInt) else 0) =
      GInt.ofInt (if s = piSwapIdx 2 r then 1 else 0) := by
    intro r s; by_cases h : s = piSwapIdx 2 r
    · simp [h]; rfl
    · simp [h]; rfl
  have hmul : matMul 16 (fun r s => if s = piSwapIdx 2 r then (1 : GInt) else 0)
                        (matPowPos 16 (transferL 2 2 (W_GInt a b)) k) i i =
      matMul 16 (fun r s => GInt.ofInt (if s = piSwapIdx 2 r then 1 else 0))
                (fun r s => GInt.ofInt (iMatPowPos 16 (L_W a b) k r s)) i i := by
    unfold matMul; apply gSum_congr; intro r _
    dsimp only; rw [hPi i r, matPowPos_W_eq_ofInt a b k r i]
  rw [hmul, lift_iMatMul]

/-- **Theorem 2C**: Minimal 4-entry `±1` integer counterexample at `m = 3`:
    `Z_{Dic_3}(W(1, 1); r, s, 1) = -2 < 0`. -/
theorem Z_dic_3_W11_eq_neg2 :
    Z_dic 2 2 3 (W_GInt 1 1) = GInt.ofInt (-2) := by
  rw [Z_dic_W_eq_P_val 1 1 2]
  decide

end DicyclicTransfer
