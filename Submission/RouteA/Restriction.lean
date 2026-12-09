import Mathlib

namespace Submission


/-!
## Part 1: Pure-Integer 2D Crystallographic Restriction (`SL(2, ℤ)`)
Proves that every finite-order matrix `M ∈ SL(2, ℤ)` with `|tr(M)| ≤ 2` satisfies
`M^k = I` for `k ∈ {1, 2, 3, 4, 6}` using only 2×2 Cayley–Hamilton and integer
ring identities (zero trigonometry, zero floating-point, zero `native_decide`).
-/
namespace CrystallographicRestriction

@[ext]
structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2Z

def one : Mat2Z := ⟨1, 0, 0, 1⟩
def negOne : Mat2Z := ⟨-1, 0, 0, -1⟩
def zero : Mat2Z := ⟨0, 0, 0, 0⟩

def add (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def sub (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩

def smul (k : Int) (X : Mat2Z) : Mat2Z :=
  ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩

def mul (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def pow (M : Mat2Z) : Nat → Mat2Z
  | 0 => one
  | n + 1 => mul M (pow M n)

def tr (M : Mat2Z) : Int := M.a + M.d
def det (M : Mat2Z) : Int := M.a * M.d - M.b * M.c

theorem mul_one (M : Mat2Z) : mul M one = M := by
  ext <;> simp [mul, one]

theorem one_mul (M : Mat2Z) : mul one M = M := by
  ext <;> simp [mul, one]

theorem negOne_mul_negOne : mul negOne negOne = one := by
  decide

theorem mul_assoc (X Y Z : Mat2Z) : mul (mul X Y) Z = mul X (mul Y Z) := by
  ext <;> simp [mul] <;> ring

theorem mul_add (X Y Z : Mat2Z) : mul X (add Y Z) = add (mul X Y) (mul X Z) := by
  ext <;> simp [mul, add] <;> ring

theorem mul_sub (X Y Z : Mat2Z) : mul X (sub Y Z) = sub (mul X Y) (mul X Z) := by
  ext <;> simp [mul, sub] <;> ring

theorem mul_smul (k : Int) (X Y : Mat2Z) : mul X (smul k Y) = smul k (mul X Y) := by
  ext <;> simp [mul, smul] <;> ring

theorem pow_add (M : Mat2Z) (m n : Nat) :
    pow M (m + n) = mul (pow M m) (pow M n) := by
  induction m with
  | zero => simp [pow, one_mul]
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    show pow M ((k + n) + 1) = mul (mul M (pow M k)) (pow M n)
    simp [pow, ih, mul_assoc]

/-- Cayley–Hamilton for `SL(2, ℤ)`: `M² = tr(M) • M - I`. -/
theorem cayley_hamilton_sl2 (M : Mat2Z) (hdet : M.det = 1) :
    mul M M = sub (smul M.tr M) one := by
  simp only [det] at hdet
  ext
  · simp only [mul, sub, smul, tr, one]
    calc M.a * M.a + M.b * M.c
        = (M.a + M.d) * M.a - (M.a * M.d - M.b * M.c) := by ring
      _ = (M.a + M.d) * M.a - 1 := by rw [hdet]
  · simp [mul, sub, smul, tr, one]; ring
  · simp [mul, sub, smul, tr, one]; ring
  · simp only [mul, sub, smul, tr, one]
    calc M.c * M.b + M.d * M.d
        = (M.a + M.d) * M.d - (M.a * M.d - M.b * M.c) := by ring
      _ = (M.a + M.d) * M.d - 1 := by rw [hdet]

/-- Nilpotent trace-2 power formula: `M^n = I + n • (M - I)`. -/
theorem pow_of_tr_two (M : Mat2Z) (hdet : M.det = 1) (htr : M.tr = 2) :
    ∀ n : Nat, pow M n = add one (smul n (sub M one)) := by
  intro n
  induction n with
  | zero => ext <;> simp [pow, add, smul, one]
  | succ k ih =>
    have hch := cayley_hamilton_sl2 M hdet
    rw [htr] at hch
    show mul M (pow M k) = add one (smul (k + 1 : Nat) (sub M one))
    rw [ih, mul_add, mul_one, mul_smul, mul_sub, mul_one, hch]
    ext <;> simp [add, sub, smul, one] <;> ring

/-- Finite-order `SL(2, ℤ)` matrix of trace `2` is `I`. -/
theorem eq_one_of_tr_two (M : Mat2Z) (hdet : M.det = 1) (htr : M.tr = 2)
    {n : Nat} (hn : 0 < n) (hpow : pow M n = one) : M = one := by
  have h := pow_of_tr_two M hdet htr n
  rw [hpow] at h
  have hn' : (n : Int) ≠ 0 := by omega
  ext
  · have ha : (1 : Int) = 1 + (n : Int) * (M.a - 1) := congrArg Mat2Z.a h
    have hmul : (n : Int) * (M.a - 1) = 0 := by linarith
    rcases Int.mul_eq_zero.mp hmul with h0 | h1
    · exact absurd h0 hn'
    · show M.a = 1
      omega
  · have hb : (0 : Int) = 0 + (n : Int) * (M.b - 0) := congrArg Mat2Z.b h
    have hmul : (n : Int) * M.b = 0 := by linarith
    rcases Int.mul_eq_zero.mp hmul with h0 | h1
    · exact absurd h0 hn'
    · exact h1
  · have hc : (0 : Int) = 0 + (n : Int) * (M.c - 0) := congrArg Mat2Z.c h
    have hmul : (n : Int) * M.c = 0 := by linarith
    rcases Int.mul_eq_zero.mp hmul with h0 | h1
    · exact absurd h0 hn'
    · exact h1
  · have hd : (1 : Int) = 1 + (n : Int) * (M.d - 1) := congrArg Mat2Z.d h
    have hmul : (n : Int) * (M.d - 1) = 0 := by linarith
    rcases Int.mul_eq_zero.mp hmul with h0 | h1
    · exact absurd h0 hn'
    · show M.d = 1
      omega

/-- Finite-order `SL(2, ℤ)` matrix of trace `-2` is `-I`. -/
theorem eq_negOne_of_tr_neg_two (M : Mat2Z) (hdet : M.det = 1) (htr : M.tr = -2)
    {n : Nat} (hn : 0 < n) (hpow : pow M n = one) : M = negOne := by
  let N : Mat2Z := smul (-1) M
  have hNdet : N.det = 1 := by
    calc N.det = M.det := by simp [N, det, smul]
      _ = 1 := hdet
  have hNtr : N.tr = 2 := by
    simp only [N, tr, smul] at htr ⊢
    omega
  have hpow2 : pow M (n + n) = one := by
    rw [pow_add, hpow, mul_one]
  have hNpow_even : ∀ k : Nat, pow N (k + k) = pow M (k + k) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      have hidx : j + 1 + (j + 1) = 2 + (j + j) := by omega
      have stepN : pow N (j + 1 + (j + 1)) = mul (mul N N) (pow N (j + j)) := by
        rw [hidx, pow_add]; simp [pow, mul_one]
      have stepM : pow M (j + 1 + (j + 1)) = mul (mul M M) (pow M (j + j)) := by
        rw [hidx, pow_add]; simp [pow, mul_one]
      have hsq : mul N N = mul M M := by
        ext <;> simp [N, mul, smul]
      rw [stepN, stepM, hsq, ih]
  have hN1 : N = one :=
    eq_one_of_tr_two N hNdet hNtr (by omega : 0 < n + n) ((hNpow_even n).trans hpow2)
  ext
  · have := congrArg Mat2Z.a hN1; simp only [N, smul, one, negOne] at this ⊢; omega
  · have := congrArg Mat2Z.b hN1; simp only [N, smul, one, negOne] at this ⊢; omega
  · have := congrArg Mat2Z.c hN1; simp only [N, smul, one, negOne] at this ⊢; omega
  · have := congrArg Mat2Z.d hN1; simp only [N, smul, one, negOne] at this ⊢; omega

/-- **2D Crystallographic Restriction Theorem**:
    Every finite-order `M ∈ SL(2, ℤ)` with `-2 ≤ tr(M) ≤ 2` has order dividing
    `1, 2, 3, 4,` or `6`. -/
theorem crystallographic_restriction_2d (M : Mat2Z)
    (hdet : M.det = 1) (hlo : -2 ≤ M.tr) (hhi : M.tr ≤ 2)
    {n : Nat} (hn : 0 < n) (hfin : pow M n = one) :
    pow M 1 = one ∨ pow M 2 = one ∨ pow M 3 = one ∨ pow M 4 = one ∨ pow M 6 = one := by
  have hch := cayley_hamilton_sl2 M hdet
  have hcases : M.tr = -2 ∨ M.tr = -1 ∨ M.tr = 0 ∨ M.tr = 1 ∨ M.tr = 2 := by omega
  rcases hcases with h | h | h | h | h
  · right; left
    have hM := eq_negOne_of_tr_neg_two M hdet h hn hfin
    rw [hM]; decide
  · right; right; left
    rw [h] at hch
    show mul M (mul M (mul M one)) = one
    rw [mul_one, hch, mul_sub, mul_smul, mul_one, hch]
    ext <;> simp [sub, smul, one]
  · right; right; right; left
    rw [h] at hch
    have hM2 : mul M M = negOne := by
      rw [hch]; ext <;> simp [sub, smul, one, negOne]
    have h4 : pow M 4 = mul (mul M M) (mul M M) := by
      simp [pow, mul_one, mul_assoc]
    rw [h4, hM2, negOne_mul_negOne]
  · right; right; right; right
    rw [h] at hch
    have hM3 : pow M 3 = negOne := by
      show mul M (mul M (mul M one)) = negOne
      rw [mul_one, hch, mul_sub, mul_smul, mul_one, hch]
      ext <;> simp [sub, smul, one, negOne]
    have h6 : pow M 6 = mul (pow M 3) (pow M 3) := by
      simpa using pow_add M 3 3
    rw [h6, hM3, negOne_mul_negOne]
  · left
    have hM := eq_one_of_tr_two M hdet h hn hfin
    simp [pow, mul_one, hM]

end Mat2Z
end CrystallographicRestriction

end Submission
