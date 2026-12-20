/-!
# Certificates: Exact Rational/Integer Quartic (r=2) LDLᵀ SOS Dual Certificates

Pure data definitions exported from the Clarabel O(3)-reduced r=2 quartic SOS SDP
solver (`solve_tri_bbq_sdp.py`) and independently verified by the zero-float Rust
Bareiss verifier (`tri_bbq_verifier.rs`).

Each `QuarticSOSCertificate` encodes two exact integer PSD Gram factorizations:
  - `Q1 = L1 · diag(D1) · L1ᵀ ∈ ℤ^{3×3}`  (degree-2 vector channel, `v_vec = (S0, S1, S2)`)
  - `Q2 = L2 · diag(D2) · L2ᵀ ∈ ℤ^{4×4}`  (degree-4 QUARTIC scalar channel, `v_sca = (1, g01, g12, g20)`)
on a single positive integer common denominator `scaleDen > 0`.
-/

namespace TriangularBBQ

structure QuarticSOSCertificate where
  jNum : Int
  jDen : Int
  kNum : Int
  kDen : Int
  lamNum : Int
  lamDen : Int
  scaleDen : Int
  l1Mat : Fin 3 → Fin 3 → Int
  d1Vec : Fin 3 → Int
  l2Mat : Fin 4 → Fin 4 → Int
  d2Vec : Fin 4 → Int

private def mkMat3 (r0 r1 r2 : Fin 3 → Int) : Fin 3 → Fin 3 → Int
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2

private def mkVec3 (a0 a1 a2 : Int) : Fin 3 → Int
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2

private def mkMat4 (r0 r1 r2 r3 : Fin 4 → Int) : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3

private def mkVec4 (a0 a1 a2 a3 : Int) : Fin 4 → Int
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

/-- `θ ≈ 0.2048π`, `(J, K) = (4/5, 3/5)`, `λ = -3/4`, `S = 20` (120° AFM: rank Q1=1, Q2=3). -/
def cert_bbq_120 : QuarticSOSCertificate :=
  { jNum := 4, jDen := 5, kNum := 3, kDen := 5, lamNum := -3, lamDen := 4, scaleDen := 20
    l1Mat := mkMat3
      (mkVec3 1 0 0)
      (mkVec3 1 1 0)
      (mkVec3 1 0 1)
    d1Vec := mkVec3 2 0 0
    l2Mat := mkMat4
      (mkVec4 3 0 0 0)
      (mkVec4 2 2 0 0)
      (mkVec4 2 (-1) 1 0)
      (mkVec4 2 (-1) (-1) 1)
    d2Vec := mkVec4 1 2 6 0 }

/-- `θ ≈ 0.2866π`, `(J, K) = (96, 121)`, `λ = -6912/121`, `S = 726` (AFM umbrella: rank Q1=0, Q2=3). -/
def cert_bbq_afm_umb : QuarticSOSCertificate :=
  { jNum := 96, jDen := 1, kNum := 121, kDen := 1, lamNum := -6912, lamDen := 121, scaleDen := 726
    l1Mat := mkMat3
      (mkVec3 1 0 0)
      (mkVec3 0 1 0)
      (mkVec3 0 0 1)
    d1Vec := mkVec3 0 0 0
    l2Mat := mkMat4
      (mkVec4 144 0 0 0)
      (mkVec4 121 2 0 0)
      (mkVec4 121 (-1) 1 0)
      (mkVec4 121 (-1) (-1) 1)
    d2Vec := mkVec4 2 14641 43923 0 }

/-- `θ ≈ 0.2952π`, `(J, K) = (3/5, 4/5)`, `λ = -27/80`, `S = 240` (frustrated umbrella: rank Q1=0, Q2=3). -/
def cert_bbq_frust_afm : QuarticSOSCertificate :=
  { jNum := 3, jDen := 5, kNum := 4, kDen := 5, lamNum := -27, lamDen := 80, scaleDen := 240
    l1Mat := mkMat3
      (mkVec3 1 0 0)
      (mkVec3 0 1 0)
      (mkVec3 0 0 1)
    d1Vec := mkVec3 0 0 0
    l2Mat := mkMat4
      (mkVec4 9 0 0 0)
      (mkVec4 8 2 0 0)
      (mkVec4 8 (-1) 1 0)
      (mkVec4 8 (-1) (-1) 1)
    d2Vec := mkVec4 1 32 96 0 }

/-- `θ = 0.5000π`, `(J, K) = (0, 1)`, `λ = 0`, `S = 1` (extensively degenerate orthogonal: rank Q1=0, Q2=3). -/
def cert_bbq_orth : QuarticSOSCertificate :=
  { jNum := 0, jDen := 1, kNum := 1, kDen := 1, lamNum := 0, lamDen := 1, scaleDen := 1
    l1Mat := mkMat3
      (mkVec3 1 0 0)
      (mkVec3 0 1 0)
      (mkVec3 0 0 1)
    d1Vec := mkVec3 0 0 0
    l2Mat := mkMat4
      (mkVec4 1 0 0 0)
      (mkVec4 0 1 0 0)
      (mkVec4 0 0 1 0)
      (mkVec4 0 0 0 1)
    d2Vec := mkVec4 0 1 1 1 }

/-- `θ ≈ 0.7952π`, `(J, K) = (-4/5, 3/5)`, `λ = -4/5`, `S = 10` (frustrated FM umbrella: rank Q1=0, Q2=3). -/
def cert_bbq_frust_fm : QuarticSOSCertificate :=
  { jNum := -4, jDen := 5, kNum := 3, kDen := 5, lamNum := -4, lamDen := 5, scaleDen := 10
    l1Mat := mkMat3
      (mkVec3 1 0 0)
      (mkVec3 0 1 0)
      (mkVec3 0 0 1)
    d1Vec := mkVec3 0 0 0
    l2Mat := mkMat4
      (mkVec4 2 0 0 0)
      (mkVec4 (-1) 2 0 0)
      (mkVec4 (-1) (-1) 1 0)
      (mkVec4 (-1) (-1) (-1) 1)
    d2Vec := mkVec4 2 1 3 0 }

/-- `θ ≈ 0.8369π`, `(J, K) = (-16, 9)`, `λ = -64/3`, `S = 6` (FM umbrella: rank Q1=0, Q2=3). -/
def cert_bbq_fm_umb : QuarticSOSCertificate :=
  { jNum := -16, jDen := 1, kNum := 9, kDen := 1, lamNum := -64, lamDen := 3, scaleDen := 6
    l1Mat := mkMat3
      (mkVec3 1 0 0)
      (mkVec3 0 1 0)
      (mkVec3 0 0 1)
    d1Vec := mkVec3 0 0 0
    l2Mat := mkMat4
      (mkVec4 8 0 0 0)
      (mkVec4 (-3) 2 0 0)
      (mkVec4 (-3) (-1) 1 0)
      (mkVec4 (-3) (-1) (-1) 1)
    d2Vec := mkVec4 2 9 27 0 }

/-- `θ ≈ 0.8743π`, `(J, K) = (-12/13, 5/13)`, `λ = -21/13`, `S = 78` (ferromagnet: rank Q1=2, Q2=3). -/
def cert_bbq_ferro : QuarticSOSCertificate :=
  { jNum := -12, jDen := 13, kNum := 5, kDen := 13, lamNum := -21, lamDen := 13, scaleDen := 78
    l1Mat := mkMat3
      (mkVec3 2 0 0)
      (mkVec3 (-1) 1 0)
      (mkVec3 (-1) (-1) 1)
    d1Vec := mkVec3 3 9 0
    l2Mat := mkMat4
      (mkVec4 3 0 0 0)
      (mkVec4 (-1) 2 0 0)
      (mkVec4 (-1) (-1) 1 0)
      (mkVec4 (-1) (-1) (-1) 1)
    d2Vec := mkVec4 10 5 15 0 }

end TriangularBBQ
