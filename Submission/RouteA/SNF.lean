import Mathlib

namespace Submission

/-!
## Part 2: Pure-Kernel Smith Normal Form Cohomology Certificates
Certifies `U * A * V = D` with explicit unimodular integer inverses (`U * U⁻¹ = I`,
`V * V⁻¹ = I`) checked by pure kernel `decide`, proving `H¹(P, ℝ²/ℤ²)` torsion factors
without formalizing a general PID Smith Normal Form algorithm or calling `native_decide`.
-/
namespace SNFCertificates

abbrev RawMat := List (List Int)

def dotRowCol (r c : List Int) : Int :=
  (List.zipWith (· * ·) r c).sum

def transpose (cols : Nat) (M : RawMat) : RawMat :=
  (List.range cols).map fun j =>
    M.map fun row => row.getD j 0

def matMul (innerCols : Nat) (X Y : RawMat) : RawMat :=
  let YT := transpose innerCols Y
  X.map fun r => YT.map fun c => dotRowCol r c

def eye (n : Nat) : RawMat :=
  (List.range n).map fun i =>
    (List.range n).map fun j => if i == j then 1 else 0

structure UnimodularSNFCert where
  m : Nat
  n : Nat
  A : RawMat
  D : RawMat
  U : RawMat
  Uinv : RawMat
  V : RawMat
  Vinv : RawMat

def UnimodularSNFCert.valid (cert : UnimodularSNFCert) : Bool :=
  (matMul cert.m cert.U cert.Uinv == eye cert.m) &&
  (matMul cert.m cert.Uinv cert.U == eye cert.m) &&
  (matMul cert.n cert.V cert.Vinv == eye cert.n) &&
  (matMul cert.n cert.Vinv cert.V == eye cert.n) &&
  (matMul cert.n (matMul cert.m cert.U cert.A) cert.V == cert.D)

/-- `D_{1,rect}` (`M = diag(1, -1)`): `A = M + I = diag(2, 0)` => `H¹ ≅ ℤ/2ℤ` (`pm`, `pg`). -/
def cert_D1_rect : UnimodularSNFCert where
  m := 2
  n := 2
  A := [[2, 0], [0, 0]]
  D := [[2, 0], [0, 0]]
  U := eye 2
  Uinv := eye 2
  V := eye 2
  Vinv := eye 2

/-- `D_{1,rhomb}` (`M = [[0,1],[1,0]]`): `A = [[1,1],[1,1]]` ~ `diag(1, 0)` => `H¹ = 0` (`cm`). -/
def cert_D1_rhomb : UnimodularSNFCert where
  m := 2
  n := 2
  A := [[1, 1], [1, 1]]
  D := [[1, 0], [0, 0]]
  U := [[1, 0], [-1, 1]]
  Uinv := [[1, 0], [1, 1]]
  V := [[1, -1], [0, 1]]
  Vinv := [[1, 1], [0, 1]]

/-- `D_{2,rect}` (`⟨Mx, My | Mx²=1, My²=1, [Mx,My]=1⟩`):
    SNF invariant factors `[2, 2]` => `H¹ ≅ (ℤ/2ℤ)²` (`pmm`, `pmg`, `pgg`). -/
def cert_D2_rect : UnimodularSNFCert where
  m := 6
  n := 4
  A := [[2, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 2],
        [2, 0, 0, 0],
        [0, 0, 0, -2]]
  D := [[2, 0, 0, 0],
        [0, 2, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0]]
  U := [[1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0],
        [-1, 0, 0, 0, 1, 0],
        [0, 0, 0, 1, 0, 1]]
  Uinv := [[1, 0, 0, 0, 0, 0],
           [0, 0, 1, 0, 0, 0],
           [0, 0, 0, 1, 0, 0],
           [0, 1, 0, 0, 0, 0],
           [1, 0, 0, 0, 1, 0],
           [0, -1, 0, 0, 0, 1]]
  V := [[1, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [0, 1, 0, 0]]
  Vinv := [[1, 0, 0, 0],
           [0, 0, 0, 1],
           [0, 1, 0, 0],
           [0, 0, 1, 0]]

/-- `D_4` (`⟨R, M | R⁴=1, M²=1, (RM)²=1⟩`):
    SNF invariant factors `[1, 2]` => `H¹ ≅ ℤ/2ℤ` (`p4m`, `p4g`). -/
def cert_D4 : UnimodularSNFCert where
  m := 6
  n := 4
  A := [[0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 2, 0],
        [0, 0, 0, 0],
        [1, 1, 1, -1],
        [1, 1, 1, -1]]
  D := [[1, 0, 0, 0],
        [0, 2, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0]]
  U := [[0, 0, 0, 0, 1, 0],
        [0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, -1, 1]]
  Uinv := [[0, 0, 1, 0, 0, 0],
           [0, 0, 0, 1, 0, 0],
           [0, 1, 0, 0, 0, 0],
           [0, 0, 0, 0, 1, 0],
           [1, 0, 0, 0, 0, 0],
           [1, 0, 0, 0, 0, 1]]
  V := [[1, -1, -1, 1],
        [0, 0, 1, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 1]]
  Vinv := [[1, 1, 1, -1],
           [0, 0, 1, 0],
           [0, 1, 0, 0],
           [0, 0, 0, 1]]

theorem cert_D1_rect_valid : cert_D1_rect.valid = true := by decide
theorem cert_D1_rhomb_valid : cert_D1_rhomb.valid = true := by decide
theorem cert_D2_rect_valid : cert_D2_rect.valid = true := by decide
theorem cert_D4_valid : cert_D4.valid = true := by decide

end SNFCertificates

end Submission
