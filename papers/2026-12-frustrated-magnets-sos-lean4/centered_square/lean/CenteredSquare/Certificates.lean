/-!
# Certificates: Exact Rational LDLᵀ / SOS Dual Certificates

Contains the exact Clarabel-derived integer-scaled `LDLᵀ` sum-of-squares dual certificates
for the 2D centered-square classical Heisenberg model across both the frustrated canted phase
(`0 < J2/J1 ≤ 2`, rank 3) and the collinear ferrimagnetic phase (`J2/J1 > 2`, rank 4).
-/

namespace CenteredSquare

/-- Exact integer-scaled `5 × 5` `LDLᵀ` SOS certificate on the 5-spin centered-square plaquette
    `(A_{0,0}, A_{1,0}, A_{0,1}, A_{1,1}, B_{0,0})`.
    Represents `Q = (1 / scaleDen) * L * diag(D) * Lᵀ` with `D_k ≥ 0`. -/
structure SOSCertificate where
  j1Num : Int
  j1Den : Int
  j2Num : Int
  j2Den : Int
  lamNum : Int
  lamDen : Int
  scaleDen : Int
  dVec : Fin 5 → Int
  lMat : Fin 5 → Fin 5 → Int

/-- Helper to construct a `Fin 5 → Int` vector from 5 entries. -/
def vec5 (a0 a1 a2 a3 a4 : Int) : Fin 5 → Int
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4

/-- Helper to construct a `5 × 5` integer matrix from 5 rows. -/
def mat5 (r0 r1 r2 r3 r4 : Fin 5 → Int) : Fin 5 → Fin 5 → Int
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3
  | ⟨4, _⟩ => r4

/-- Clarabel-derived exact SOS certificate for J1 = 1, J2 = 1/2, λ = -9/8 (rank 3). -/
def cert_J2_1_2 : SOSCertificate where
  j1Num := 1
  j1Den := 1
  j2Num := 1
  j2Den := 2
  lamNum := -9
  lamDen := 8
  scaleDen := 32
  dVec := vec5 2 2 1 0 0
  lMat := mat5
    (vec5 2 0 0 0 0)
    (vec5 1 1 2 0 0)
    (vec5 1 1 (-2) 0 0)
    (vec5 0 2 0 0 0)
    (vec5 1 1 0 0 0)

/-- Clarabel-derived exact SOS certificate for J1 = 1, J2 = 1, λ = -3/2 (rank 3). -/
def cert_J2_1 : SOSCertificate where
  j1Num := 1
  j1Den := 1
  j2Num := 1
  j2Den := 1
  lamNum := -3
  lamDen := 2
  scaleDen := 32
  dVec := vec5 4 1 1 0 0
  lMat := mat5
    (vec5 1 2 0 0 0)
    (vec5 1 0 2 0 0)
    (vec5 1 0 (-2) 0 0)
    (vec5 1 (-2) 0 0 0)
    (vec5 2 0 0 0 0)

/-- Clarabel-derived exact SOS certificate for J1 = 1, J2 = 6/5, λ = -43/25 (rank 3). -/
def cert_J2_6_5 : SOSCertificate where
  j1Num := 1
  j1Den := 1
  j2Num := 6
  j2Den := 5
  lamNum := -43
  lamDen := 25
  scaleDen := 28800
  dVec := vec5 144 25 25 0 0
  lMat := mat5
    (vec5 5 12 0 0 0)
    (vec5 5 0 12 0 0)
    (vec5 5 0 (-12) 0 0)
    (vec5 5 (-12) 0 0 0)
    (vec5 12 0 0 0 0)

/-- Clarabel-derived exact SOS certificate for J1 = 1, J2 = 3/2, λ = -17/8 (rank 3). -/
def cert_J2_3_2 : SOSCertificate where
  j1Num := 1
  j1Den := 1
  j2Num := 3
  j2Den := 2
  lamNum := -17
  lamDen := 8
  scaleDen := 72
  dVec := vec5 9 1 1 0 0
  lMat := mat5
    (vec5 1 3 0 0 0)
    (vec5 1 0 3 0 0)
    (vec5 1 0 (-3) 0 0)
    (vec5 1 (-3) 0 0 0)
    (vec5 3 0 0 0 0)

/-- Clarabel-derived exact SOS certificate for J1 = 1, J2 = 8/5, λ = -57/25 (rank 3). -/
def cert_J2_8_5 : SOSCertificate where
  j1Num := 1
  j1Den := 1
  j2Num := 8
  j2Den := 5
  lamNum := -57
  lamDen := 25
  scaleDen := 51200
  dVec := vec5 256 25 25 0 0
  lMat := mat5
    (vec5 5 16 0 0 0)
    (vec5 5 0 16 0 0)
    (vec5 5 0 (-16) 0 0)
    (vec5 5 (-16) 0 0 0)
    (vec5 16 0 0 0 0)

/-- Clarabel-derived exact SOS certificate for J1 = 1, J2 = 5/2, λ = -4 (rank 4, ferrimagnetic). -/
def cert_J2_5_2 : SOSCertificate where
  j1Num := 1
  j1Den := 1
  j2Num := 5
  j2Den := 2
  lamNum := -4
  lamDen := 1
  scaleDen := 175616
  dVec := vec5 560 49 48 21 0
  lMat := mat5
    (vec5 7 28 0 0 0)
    (vec5 7 (-4) 28 0 0)
    (vec5 7 (-4) (-21) 28 0)
    (vec5 7 (-20) (-7) (-28) 0)
    (vec5 28 0 0 0 0)

end CenteredSquare
