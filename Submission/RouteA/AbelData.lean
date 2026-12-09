import Submission.RouteA.AbelCert

/-!
# Abelianization certificates for the seventeen groups

Generated data (characters, dual elements, commutators) for each catalog entry, checked by
`decide` and `omega`.  `abelianization` states the result for the standard models.
-/

namespace Submission.WallpaperCatalog

open CrystallographicRestriction Submission.Plane

set_option maxRecDepth 100000

/-- Certificate for `p1`. -/
def cert_p1 : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩]
  specs := [
    ⟨-2, -1, [(⟨1, 0, 0, 1⟩, 0)], 0⟩,
    ⟨-1, -1, [(⟨1, 0, 0, 1⟩, 0)], 0⟩]
  duals := [
    (⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, -4)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩)]
  v1 := (0, 0)
  v2 := (0, 0)

theorem cert_p1_valid : cert_p1.Valid (igensL .p1) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    subst he'
    · have h0 : ((0 : ℕ) : ℤ) ∣ (0 + ((-2) * (2 * a1) + (-1) * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      rw [Nat.cast_zero, zero_dvd_iff] at h0
      have h1 : ((0 : ℕ) : ℤ) ∣ (0 + ((-1) * (2 * a1) + (-1) * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      rw [Nat.cast_zero, zero_dvd_iff] at h1
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, 0, 0, ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = 0 * 0 + 0 * 0
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = 0 * 0 + 0 * 0
        omega

/-- Certificate for `p2`. -/
def cert_p2 : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 2)], 2⟩,
    ⟨0, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0)], 2⟩,
    ⟨1, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0)], 2⟩]
  duals := [
    (⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩, ⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -4)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, 2)⟩, ⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 4)⟩)]
  v1 := (-4, 0)
  v2 := (0, -4)

theorem cert_p2_valid : cert_p2.Valid (igensL .p2) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-4) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 16), (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 16), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-4) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 16) * (-4) + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 16) * 0
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-4) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 16) * 0 + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 16) * (-4)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega

/-- Certificate for `pm`. -/
def cert_pm : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩]
  specs := [
    ⟨-1, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨1, 0, 0, -1⟩, 0)], 0⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨1, 0, 0, -1⟩, 2)], 2⟩,
    ⟨0, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨1, 0, 0, -1⟩, 0)], 2⟩]
  duals := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -4)⟩, ⟨⟨1, 0, 0, 1⟩, (2, -4)⟩),
    (⟨⟨1, 0, 0, -1⟩, (0, -4)⟩, ⟨⟨1, 0, 0, -1⟩, (0, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -2)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩, ⟨⟨1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -4)⟩)]
  v1 := (0, 4)
  v2 := (0, 0)

theorem cert_pm_valid : cert_pm.Valid (igensL .pm) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · have h0 : ((0 : ℕ) : ℤ) ∣ (0 + ((-1) * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      rw [Nat.cast_zero, zero_dvd_iff] at h0
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, ((0 + 2 * a2) / 4), 0, ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = ((0 + 2 * a2) / 4) * 0 + 0 * 0
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = ((0 + 2 * a2) / 4) * 4 + 0 * 0
        omega
    · have h0 : ((0 : ℕ) : ℤ) ∣ (0 + ((-1) * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      rw [Nat.cast_zero, zero_dvd_iff] at h0
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega

/-- Certificate for `pg`. -/
def cert_pg : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (1, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩]
  specs := [
    ⟨-2, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨1, 0, 0, -1⟩, 0)], 0⟩,
    ⟨0, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨1, 0, 0, -1⟩, 0)], 2⟩]
  duals := [
    (⟨⟨1, 0, 0, -1⟩, (-1, -4)⟩, ⟨⟨1, 0, 0, -1⟩, (1, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -2)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -4)⟩)]
  v1 := (0, 4)
  v2 := (0, 0)

theorem cert_pg_valid : cert_pg.Valid (igensL .pg) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · have h0 : ((0 : ℕ) : ℤ) ∣ (0 + ((-2) * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      rw [Nat.cast_zero, zero_dvd_iff] at h0
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, ((0 + 2 * a2) / 4), 0, ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = ((0 + 2 * a2) / 4) * 0 + 0 * 0
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = ((0 + 2 * a2) / 4) * 4 + 0 * 0
        omega
    · have h0 : ((0 : ℕ) : ℤ) ∣ ((-2) + ((-2) * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      rw [Nat.cast_zero, zero_dvd_iff] at h0
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega

/-- Certificate for `cm`. -/
def cert_cm : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩]
  specs := [
    ⟨-1, -1, [(⟨1, 0, 0, 1⟩, 0), (⟨0, 1, 1, 0⟩, 0)], 0⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨0, 1, 1, 0⟩, 2)], 2⟩]
  duals := [
    (⟨⟨1, 0, 0, 1⟩, (-4, 2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 4)⟩),
    (⟨⟨0, 1, 1, 0⟩, (-4, 4)⟩, ⟨⟨0, 1, 1, 0⟩, (-4, 4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨0, 1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨0, 1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩)]
  v1 := (2, -2)
  v2 := (0, 0)

theorem cert_cm_valid : cert_cm.Valid (igensL .cm) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · have h0 : ((0 : ℕ) : ℤ) ∣ (0 + ((-1) * (2 * a1) + (-1) * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      rw [Nat.cast_zero, zero_dvd_iff] at h0
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, ((0 + 2 * a1) / 2), 0, ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = ((0 + 2 * a1) / 2) * 2 + 0 * 0
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = ((0 + 2 * a1) / 2) * (-2) + 0 * 0
        omega
    · have h0 : ((0 : ℕ) : ℤ) ∣ (0 + ((-1) * (2 * a1) + (-1) * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      rw [Nat.cast_zero, zero_dvd_iff] at h0
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega

/-- Certificate for `pmm`. -/
def cert_pmm : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (0, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, 1⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨1, 0, 0, -1⟩, 2), (⟨-1, 0, 0, 1⟩, 2)], 2⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 2), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, 1⟩, 2)], 2⟩,
    ⟨0, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, 1⟩, 0)], 2⟩,
    ⟨1, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, 1⟩, 0)], 2⟩]
  duals := [
    (⟨⟨1, 0, 0, -1⟩, (-4, -4)⟩, ⟨⟨1, 0, 0, -1⟩, (-4, -4)⟩),
    (⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩, ⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -4)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩, ⟨⟨1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, -2)⟩, ⟨⟨-1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨-1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, 0)⟩)]
  v1 := (0, -4)
  v2 := (4, 0)

theorem cert_pmm_valid : cert_pmm.Valid (igensL .pmm) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, 1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have h3 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, ((0 * (0 + 2 * a1) - 4 * (0 + 2 * a2)) / 16), ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 16), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = ((0 * (0 + 2 * a1) - 4 * (0 + 2 * a2)) / 16) * 0 + ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 16) * 4
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = ((0 * (0 + 2 * a1) - 4 * (0 + 2 * a2)) / 16) * (-4) + ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 16) * 0
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have h3 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have h3 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have h3 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      exfalso; omega

/-- Certificate for `pmg`. -/
def cert_pmg : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (1, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩,
    ⟨⟨-1, 0, 0, 1⟩, (-1, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨1, 0, 0, -1⟩, 2), (⟨-1, 0, 0, 1⟩, 2)], 2⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 2), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, 1⟩, 2)], 2⟩,
    ⟨0, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, 1⟩, 0)], 2⟩]
  duals := [
    (⟨⟨1, 0, 0, -1⟩, (-3, -4)⟩, ⟨⟨1, 0, 0, -1⟩, (-3, -4)⟩),
    (⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩, ⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 4)⟩),
    (⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 0)⟩),
    (⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (1, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩)]
  v1 := (0, -4)
  v2 := (2, 0)

theorem cert_pmg_valid : cert_pmg.Valid (igensL .pmg) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨1, 0, 0, -1⟩, (1, 0)⟩,
      ⟨⟨-1, 0, 0, 1⟩, (-1, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, ((0 * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 8), ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = ((0 * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 8) * 0 + ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 8) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = ((0 * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 8) * (-4) + ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 8) * 0
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega

/-- Certificate for `pgg`. -/
def cert_pgg : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (1, 1)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩,
    ⟨⟨-1, 0, 0, 1⟩, (-1, -1)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 2), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, 1⟩, 2)], 2⟩,
    ⟨2, 2, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨1, 0, 0, -1⟩, 6), (⟨-1, 0, 0, 1⟩, 6)], 4⟩]
  duals := [
    (⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩, ⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩),
    (⟨⟨1, 0, 0, -1⟩, (-3, -3)⟩, ⟨⟨1, 0, 0, -1⟩, (-3, -1)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -1)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -1)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 4)⟩),
    (⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -1)⟩, ⟨⟨1, 0, 0, 1⟩, (2, -2)⟩),
    (⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨-1, 0, 0, 1⟩, (-1, -1)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩)]
  v1 := (0, -4)
  v2 := (2, -2)

theorem cert_pgg_valid : cert_pgg.Valid (igensL .pgg) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩,
      ⟨⟨-1, 0, 0, 1⟩, (-1, -1)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (0 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 8), ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 8) * 0 + ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 8) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 8) * (-4) + ((0 * (0 + 2 * a2) - (-4) * (0 + 2 * a1)) / 8) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (0 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (10 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (2 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega

/-- Certificate for `cmm`. -/
def cert_cmm : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨0, 1, 1, 0⟩, 2), (⟨0, -1, -1, 0⟩, 2)], 2⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 2), (⟨0, 1, 1, 0⟩, 0), (⟨0, -1, -1, 0⟩, 2)], 2⟩,
    ⟨1, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨0, 1, 1, 0⟩, 0), (⟨0, -1, -1, 0⟩, 0)], 2⟩]
  duals := [
    (⟨⟨0, 1, 1, 0⟩, (-4, -4)⟩, ⟨⟨0, 1, 1, 0⟩, (-4, -4)⟩),
    (⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩, ⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨-1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨0, -1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, 2)⟩, ⟨⟨0, -1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 2)⟩)]
  v1 := (-4, 0)
  v2 := (-2, -2)

theorem cert_cmm_valid : cert_cmm.Valid (igensL .cmm) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8), (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * (-4) + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * 0 + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega

/-- Certificate for `p4`. -/
def cert_p4 : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨0, 1, -1, 0⟩, (0, 0)⟩]
  specs := [
    ⟨1, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, 0⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨0, 1, -1, 0⟩, 0)], 2⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, 0⟩, 2), (⟨-1, 0, 0, -1⟩, 4), (⟨0, 1, -1, 0⟩, 6)], 4⟩]
  duals := [
    (⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩),
    (⟨⟨0, -1, 1, 0⟩, (-4, -4)⟩, ⟨⟨0, 1, -1, 0⟩, (-4, -4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, -2)⟩, ⟨⟨0, 1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨0, 1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, 2)⟩, ⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 2)⟩)]
  v1 := (-4, 0)
  v2 := (-2, -2)

theorem cert_p4_valid : cert_p4.Valid (igensL .p4) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨0, 1, -1, 0⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8), (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * (-4) + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * 0 + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (4 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (6 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega

/-- Certificate for `p4m`. -/
def cert_p4m : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨0, 1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, 1⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, 0⟩, 0), (⟨1, 0, 0, -1⟩, 2), (⟨-1, 0, 0, -1⟩, 0), (⟨0, 1, 1, 0⟩, 2), (⟨0, -1, -1, 0⟩, 2), (⟨0, 1, -1, 0⟩, 0), (⟨-1, 0, 0, 1⟩, 2)], 2⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, 0⟩, 2), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨0, 1, 1, 0⟩, 2), (⟨0, -1, -1, 0⟩, 2), (⟨0, 1, -1, 0⟩, 2), (⟨-1, 0, 0, 1⟩, 0)], 2⟩,
    ⟨1, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, 0⟩, 0), (⟨1, 0, 0, -1⟩, 0), (⟨-1, 0, 0, -1⟩, 0), (⟨0, 1, 1, 0⟩, 0), (⟨0, -1, -1, 0⟩, 0), (⟨0, 1, -1, 0⟩, 0), (⟨-1, 0, 0, 1⟩, 0)], 2⟩]
  duals := [
    (⟨⟨1, 0, 0, -1⟩, (-4, -4)⟩, ⟨⟨1, 0, 0, -1⟩, (-4, -4)⟩),
    (⟨⟨0, -1, 1, 0⟩, (-4, -4)⟩, ⟨⟨0, -1, 1, 0⟩, (-4, -4)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, -2)⟩, ⟨⟨0, 1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨0, -1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, 2)⟩, ⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 2)⟩),
    (⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-2, -2)⟩, ⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩)]
  v1 := (-4, 0)
  v2 := (-2, -2)

theorem cert_p4m_valid : cert_p4m.Valid (igensL .p4m) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨0, 1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, 1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8), (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * (-4) + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * 0 + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      refine ⟨(⟨⟨-1, 0, 0, -1⟩, (-4, -4)⟩ : LatticeGen), by decide, rfl, (((-2) * (4 + 2 * a1) - (-2) * (4 + 2 * a2)) / 8), (((-4) * (4 + 2 * a2) - 0 * (4 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - (-4) = (((-2) * (4 + 2 * a1) - (-2) * (4 + 2 * a2)) / 8) * (-4) + (((-4) * (4 + 2 * a2) - 0 * (4 + 2 * a1)) / 8) * (-2)
        omega
      · show (0 : ℤ) + 2 * a2 - (-4) = (((-2) * (4 + 2 * a1) - (-2) * (4 + 2 * a2)) / 8) * 0 + (((-4) * (4 + 2 * a2) - 0 * (4 + 2 * a1)) / 8) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      have h2 : ((2 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      exfalso; omega

/-- Certificate for `p4g`. -/
def cert_p4g : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, 0, 0, -1⟩, (1, 1)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩],
    [⟨⟨1, 0, 0, -1⟩, (1, 1)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨0, 1, 1, 0⟩, (-1, 1)⟩,
    ⟨⟨0, -1, -1, 0⟩, (1, 1)⟩,
    ⟨⟨0, 1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, 1⟩, (-1, -1)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, 0⟩, 0), (⟨1, 0, 0, -1⟩, 2), (⟨-1, 0, 0, -1⟩, 0), (⟨0, 1, 1, 0⟩, 2), (⟨0, -1, -1, 0⟩, 2), (⟨0, 1, -1, 0⟩, 0), (⟨-1, 0, 0, 1⟩, 2)], 2⟩,
    ⟨2, 2, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, 0⟩, 2), (⟨1, 0, 0, -1⟩, 6), (⟨-1, 0, 0, -1⟩, 4), (⟨0, 1, 1, 0⟩, 4), (⟨0, -1, -1, 0⟩, 0), (⟨0, 1, -1, 0⟩, 6), (⟨-1, 0, 0, 1⟩, 2)], 4⟩]
  duals := [
    (⟨⟨0, 1, 1, 0⟩, (-5, -1)⟩, ⟨⟨0, 1, 1, 0⟩, (-5, -1)⟩),
    (⟨⟨0, -1, 1, 0⟩, (-4, -4)⟩, ⟨⟨0, -1, 1, 0⟩, (-4, -2)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, -2)⟩, ⟨⟨0, 1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨0, -1, -1, 0⟩, (-1, -1)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, 2)⟩, ⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 2)⟩),
    (⟨⟨0, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, -1⟩, (-1, -1)⟩, ⟨⟨-1, 0, 0, -1⟩, (-4, -2)⟩)]
  v1 := (-4, 0)
  v2 := (-2, -2)

theorem cert_p4g_valid : cert_p4g.Valid (igensL .p4g) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨1, 0, 0, -1⟩, (1, 1)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨0, 1, 1, 0⟩, (-1, 1)⟩,
      ⟨⟨0, -1, -1, 0⟩, (1, 1)⟩,
      ⟨⟨0, 1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, 1⟩, (-1, -1)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (0 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8), (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * (-4) + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - (-2) * (0 + 2 * a2)) / 8) * 0 + (((-4) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 8) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (2 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (10 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (4 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨-1, 0, 0, -1⟩, (-4, -2)⟩ : LatticeGen), by decide, rfl, (((-2) * (4 + 2 * a1) - (-2) * (2 + 2 * a2)) / 8), (((-4) * (2 + 2 * a2) - 0 * (4 + 2 * a1)) / 8), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - (-4) = (((-2) * (4 + 2 * a1) - (-2) * (2 + 2 * a2)) / 8) * (-4) + (((-4) * (2 + 2 * a2) - 0 * (4 + 2 * a1)) / 8) * (-2)
        omega
      · show (0 : ℤ) + 2 * a2 - (-2) = (((-2) * (4 + 2 * a1) - (-2) * (2 + 2 * a2)) / 8) * 0 + (((-4) * (2 + 2 * a2) - 0 * (4 + 2 * a1)) / 8) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (4 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (4 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ (6 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((4 : ℕ) : ℤ) ∣ ((-2) + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega

/-- Certificate for `p3`. -/
def cert_p3 : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩, ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, -1⟩, 2), (⟨-1, 1, -1, 0⟩, 4)], 3⟩,
    ⟨1, 1, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, -1⟩, 0), (⟨-1, 1, -1, 0⟩, 0)], 3⟩]
  duals := [
    (⟨⟨0, -1, 1, -1⟩, (-4, -2)⟩, ⟨⟨-1, 1, -1, 0⟩, (-4, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-4, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨-1, 1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨-1, 1, -1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩)]
  v1 := (-4, -2)
  v2 := (2, -2)

theorem cert_p3_valid : cert_p3.Valid (igensL .p3) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · have h0 : ((3 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((3 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 12), (((-4) * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 12) * (-4) + (((-4) * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 12) * (-2) + (((-4) * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12) * (-2)
        omega
    · have h0 : ((3 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((3 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((3 : ℕ) : ℤ) ∣ (4 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((3 : ℕ) : ℤ) ∣ (0 + (1 * (2 * a1) + 1 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega

/-- Certificate for `p3m1`. -/
def cert_p3m1 : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩],
    [⟨⟨0, -1, -1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩, ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩, ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, -1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
    ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨1, 0, 1, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 1, 0, 1⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, -1⟩, 0), (⟨0, -1, -1, 0⟩, 2), (⟨-1, 1, -1, 0⟩, 0), (⟨1, 0, 1, -1⟩, 2), (⟨-1, 1, 0, 1⟩, 2)], 2⟩]
  duals := [
    (⟨⟨0, -1, -1, 0⟩, (-4, -4)⟩, ⟨⟨0, -1, -1, 0⟩, (-4, -4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 1, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨1, 0, 1, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨-1, 1, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨-1, 1, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩),
    (⟨⟨0, -1, -1, 0⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩),
    (⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨0, -1, -1, 0⟩, (-2, -2)⟩, ⟨⟨-1, 1, -1, 0⟩, (0, -2)⟩)]
  v1 := (0, -2)
  v2 := (2, 0)

theorem cert_p3m1_valid : cert_p3m1.Valid (igensL .p3m1) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
      ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨1, 0, 1, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 1, 0, 1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, ((0 * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 4), ((0 * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 4), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = ((0 * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 4) * 0 + ((0 * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 4) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = ((0 * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 4) * (-2) + ((0 * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 4) * 0
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      refine ⟨(⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩ : LatticeGen), by decide, rfl, ((0 * (2 + 2 * a1) - 2 * (2 + 2 * a2)) / 4), ((0 * (2 + 2 * a2) - (-2) * (2 + 2 * a1)) / 4), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - (-2) = ((0 * (2 + 2 * a1) - 2 * (2 + 2 * a2)) / 4) * 0 + ((0 * (2 + 2 * a2) - (-2) * (2 + 2 * a1)) / 4) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - (-2) = ((0 * (2 + 2 * a1) - 2 * (2 + 2 * a2)) / 4) * (-2) + ((0 * (2 + 2 * a2) - (-2) * (2 + 2 * a1)) / 4) * 0
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      refine ⟨(⟨⟨-1, 1, -1, 0⟩, (0, -2)⟩ : LatticeGen), by decide, rfl, ((0 * (0 + 2 * a1) - 2 * (2 + 2 * a2)) / 4), ((0 * (2 + 2 * a2) - (-2) * (0 + 2 * a1)) / 4), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = ((0 * (0 + 2 * a1) - 2 * (2 + 2 * a2)) / 4) * 0 + ((0 * (2 + 2 * a2) - (-2) * (0 + 2 * a1)) / 4) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - (-2) = ((0 * (0 + 2 * a1) - 2 * (2 + 2 * a2)) / 4) * (-2) + ((0 * (2 + 2 * a2) - (-2) * (0 + 2 * a1)) / 4) * 0
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega

/-- Certificate for `p31m`. -/
def cert_p31m : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩, ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩],
    [⟨⟨0, -1, 1, -1⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
    ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨-1, 0, -1, 1⟩, (0, 0)⟩,
    ⟨⟨1, -1, 0, -1⟩, (0, 0)⟩]
  specs := [
    ⟨2, 2, [(⟨1, 0, 0, 1⟩, 0), (⟨0, -1, 1, -1⟩, 0), (⟨0, 1, 1, 0⟩, 6), (⟨-1, 1, -1, 0⟩, 0), (⟨-1, 0, -1, 1⟩, 6), (⟨1, -1, 0, -1⟩, 6)], 6⟩]
  duals := [
    (⟨⟨0, 1, 1, 0⟩, (-4, -4)⟩, ⟨⟨0, 1, 1, 0⟩, (-4, 0)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-4, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (2, -2)⟩, ⟨⟨-1, 0, -1, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (4, 2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨0, 1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 2)⟩),
    (⟨⟨0, 1, 1, 0⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, -1⟩, (-6, -6)⟩),
    (⟨⟨0, -1, 1, -1⟩, (-2, -2)⟩, ⟨⟨0, 1, 1, 0⟩, (-2, -2)⟩, ⟨⟨-1, 1, -1, 0⟩, (0, -6)⟩)]
  v1 := (-4, -2)
  v2 := (2, -2)

theorem cert_p31m_valid : cert_p31m.Valid (igensL .p31m) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
      ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨-1, 0, -1, 1⟩, (0, 0)⟩,
      ⟨⟨1, -1, 0, -1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : ((6 : ℕ) : ℤ) ∣ (0 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 12), (((-4) * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 12) * (-4) + (((-4) * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - 2 * (0 + 2 * a2)) / 12) * (-2) + (((-4) * (0 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12) * (-2)
        omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (0 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      refine ⟨(⟨⟨0, -1, 1, -1⟩, (-6, -6)⟩ : LatticeGen), by decide, rfl, (((-2) * (6 + 2 * a1) - 2 * (6 + 2 * a2)) / 12), (((-4) * (6 + 2 * a2) - (-2) * (6 + 2 * a1)) / 12), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - (-6) = (((-2) * (6 + 2 * a1) - 2 * (6 + 2 * a2)) / 12) * (-4) + (((-4) * (6 + 2 * a2) - (-2) * (6 + 2 * a1)) / 12) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - (-6) = (((-2) * (6 + 2 * a1) - 2 * (6 + 2 * a2)) / 12) * (-2) + (((-4) * (6 + 2 * a2) - (-2) * (6 + 2 * a1)) / 12) * (-2)
        omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (6 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (0 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      refine ⟨(⟨⟨-1, 1, -1, 0⟩, (0, -6)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - 2 * (6 + 2 * a2)) / 12), (((-4) * (6 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - 2 * (6 + 2 * a2)) / 12) * (-4) + (((-4) * (6 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12) * 2
        omega
      · show (0 : ℤ) + 2 * a2 - (-6) = (((-2) * (0 + 2 * a1) - 2 * (6 + 2 * a2)) / 12) * (-2) + (((-4) * (6 + 2 * a2) - (-2) * (0 + 2 * a1)) / 12) * (-2)
        omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (6 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (6 + (2 * (2 * a1) + 2 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega

/-- Certificate for `p6`. -/
def cert_p6 : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨0, 1, -1, 1⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨1, -1, 1, 0⟩, 2), (⟨0, -1, 1, -1⟩, 4), (⟨-1, 0, 0, -1⟩, 6), (⟨-1, 1, -1, 0⟩, 8), (⟨0, 1, -1, 1⟩, 10)], 6⟩]
  duals := [
    (⟨⟨1, -1, 1, 0⟩, (-4, -4)⟩, ⟨⟨0, 1, -1, 1⟩, (-4, -4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨0, 1, -1, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨0, 1, -1, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 2)⟩)]
  v1 := (-2, 0)
  v2 := (0, -2)

theorem cert_p6_valid : cert_p6.Valid (igensL .p6) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨0, 1, -1, 1⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : ((6 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 4), (((-2) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 4), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 4) * (-2) + (((-2) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 4) * 0
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 4) * 0 + (((-2) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 4) * (-2)
        omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (4 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (6 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (8 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega
    · have h0 : ((6 : ℕ) : ℤ) ∣ (10 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      exfalso; omega

/-- Certificate for `p6m`. -/
def cert_p6m : Cert where
  words := [
    [⟨⟨1, 0, 0, 1⟩, (2, 0)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨0, 1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩],
    [⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩, ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩]]
  tab := [
    ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
    ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
    ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 1, 0, 1⟩, (0, 0)⟩,
    ⟨⟨1, 0, 1, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
    ⟨⟨-1, 0, -1, 1⟩, (0, 0)⟩,
    ⟨⟨1, -1, 0, -1⟩, (0, 0)⟩,
    ⟨⟨0, 1, -1, 1⟩, (0, 0)⟩,
    ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
    ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩]
  specs := [
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨1, -1, 1, 0⟩, 0), (⟨0, 1, 1, 0⟩, 2), (⟨0, -1, 1, -1⟩, 0), (⟨-1, 1, 0, 1⟩, 2), (⟨1, 0, 1, -1⟩, 2), (⟨-1, 0, 0, -1⟩, 0), (⟨-1, 0, -1, 1⟩, 2), (⟨1, -1, 0, -1⟩, 2), (⟨0, 1, -1, 1⟩, 0), (⟨-1, 1, -1, 0⟩, 0), (⟨0, -1, -1, 0⟩, 2)], 2⟩,
    ⟨0, 0, [(⟨1, 0, 0, 1⟩, 0), (⟨1, -1, 1, 0⟩, 2), (⟨0, 1, 1, 0⟩, 0), (⟨0, -1, 1, -1⟩, 0), (⟨-1, 1, 0, 1⟩, 2), (⟨1, 0, 1, -1⟩, 2), (⟨-1, 0, 0, -1⟩, 2), (⟨-1, 0, -1, 1⟩, 0), (⟨1, -1, 0, -1⟩, 0), (⟨0, 1, -1, 1⟩, 2), (⟨-1, 1, -1, 0⟩, 0), (⟨0, -1, -1, 0⟩, 2)], 2⟩]
  duals := [
    (⟨⟨0, 1, 1, 0⟩, (-4, -4)⟩, ⟨⟨0, 1, 1, 0⟩, (-4, -4)⟩),
    (⟨⟨1, -1, 1, 0⟩, (-4, -4)⟩, ⟨⟨1, -1, 1, 0⟩, (-4, -4)⟩)]
  comms := [
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (0, -2)⟩, ⟨⟨-1, 1, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (2, 0)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, -2)⟩, ⟨⟨1, 0, 1, -1⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, -2)⟩),
    (⟨⟨1, 0, 0, 1⟩, (-2, 0)⟩, ⟨⟨1, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, 0, 0, 1⟩, (0, 2)⟩),
    (⟨⟨1, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨0, 1, 1, 0⟩, (-2, -2)⟩, ⟨⟨0, -1, 1, -1⟩, (-6, -4)⟩),
    (⟨⟨0, 1, 1, 0⟩, (-2, -2)⟩, ⟨⟨1, -1, 1, 0⟩, (-2, -2)⟩, ⟨⟨-1, 1, -1, 0⟩, (-2, -6)⟩)]
  v1 := (-2, 0)
  v2 := (0, -2)

theorem cert_p6m_valid : cert_p6m.Valid (igensL .p6m) where
  htr := by decide
  hw := by decide
  htab := by decide
  hgens := by decide
  hcl := by decide
  hspec := by decide
  hdual := by decide
  hcomm := by decide
  hv := by decide
  hcase := by
    intro e he a1 a2 h
    have he' : e ∈ ([
      ⟨⟨1, 0, 0, 1⟩, (0, 0)⟩,
      ⟨⟨1, -1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨0, 1, 1, 0⟩, (0, 0)⟩,
      ⟨⟨0, -1, 1, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 1, 0, 1⟩, (0, 0)⟩,
      ⟨⟨1, 0, 1, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, 0, -1⟩, (0, 0)⟩,
      ⟨⟨-1, 0, -1, 1⟩, (0, 0)⟩,
      ⟨⟨1, -1, 0, -1⟩, (0, 0)⟩,
      ⟨⟨0, 1, -1, 1⟩, (0, 0)⟩,
      ⟨⟨-1, 1, -1, 0⟩, (0, 0)⟩,
      ⟨⟨0, -1, -1, 0⟩, (0, 0)⟩] : List LatticeGen) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨1, 0, 0, 1⟩, (0, 0)⟩ : LatticeGen), by decide, rfl, (((-2) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 4), (((-2) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 4), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - 0 = (((-2) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 4) * (-2) + (((-2) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 4) * 0
        omega
      · show (0 : ℤ) + 2 * a2 - 0 = (((-2) * (0 + 2 * a1) - 0 * (0 + 2 * a2)) / 4) * 0 + (((-2) * (0 + 2 * a2) - 0 * (0 + 2 * a1)) / 4) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨0, -1, 1, -1⟩, (-6, -4)⟩ : LatticeGen), by decide, rfl, (((-2) * (6 + 2 * a1) - 0 * (4 + 2 * a2)) / 4), (((-2) * (4 + 2 * a2) - 0 * (6 + 2 * a1)) / 4), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - (-6) = (((-2) * (6 + 2 * a1) - 0 * (4 + 2 * a2)) / 4) * (-2) + (((-2) * (4 + 2 * a2) - 0 * (6 + 2 * a1)) / 4) * 0
        omega
      · show (0 : ℤ) + 2 * a2 - (-4) = (((-2) * (6 + 2 * a1) - 0 * (4 + 2 * a2)) / 4) * 0 + (((-2) * (4 + 2 * a2) - 0 * (6 + 2 * a1)) / 4) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (0 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      refine ⟨(⟨⟨-1, 1, -1, 0⟩, (-2, -6)⟩ : LatticeGen), by decide, rfl, (((-2) * (2 + 2 * a1) - 0 * (6 + 2 * a2)) / 4), (((-2) * (6 + 2 * a2) - 0 * (2 + 2 * a1)) / 4), ?_, ?_⟩
      · show (0 : ℤ) + 2 * a1 - (-2) = (((-2) * (2 + 2 * a1) - 0 * (6 + 2 * a2)) / 4) * (-2) + (((-2) * (6 + 2 * a2) - 0 * (2 + 2 * a1)) / 4) * 0
        omega
      · show (0 : ℤ) + 2 * a2 - (-6) = (((-2) * (2 + 2 * a1) - 0 * (6 + 2 * a2)) / 4) * 0 + (((-2) * (6 + 2 * a2) - 0 * (2 + 2 * a1)) / 4) * (-2)
        omega
    · have h0 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.head _)
      have h1 : ((2 : ℕ) : ℤ) ∣ (2 + (0 * (2 * a1) + 0 * (2 * a2))) / 2 :=
        h _ (List.Mem.tail _ (List.Mem.head _))
      exfalso; omega

/-! ### The abelianization columns of the signature table -/

/-- The abelian group recorded by the two abelianization fields of a signature:
`ℤ ^ abelFreeRank × ∏ ZMod dᵢ` over the entries `dᵢ` of `abelTorsion`
(`ZMod 0` is `ℤ`; the product ends in a trivial factor `Unit`). -/
def SigGroup (σ : InvariantSignature) : Type :=
  CompType (List.replicate σ.abelFreeRank 0 ++ σ.abelTorsion)

instance (σ : InvariantSignature) : AddCommGroup (SigGroup σ) :=
  inferInstanceAs (AddCommGroup (CompType _))

/-- **The abelianization columns are real**: for every catalog entry, the standard model
admits a homomorphism onto `ℤ ^ abelFreeRank × ∏ ZMod (abelTorsion)ᵢ` whose kernel lies in
the commutator subgroup, i.e. its abelianization is that group. -/
theorem abelianization (i : WallpaperId) : AbelIs (std (toWG i)) (SigGroup (signature i)) := by
  cases i
  · exact cert_p1.abel cert_p1_valid (tau_im _) (std_eq_act _)
  · exact cert_p2.abel cert_p2_valid (tau_im _) (std_eq_act _)
  · exact cert_pm.abel cert_pm_valid (tau_im _) (std_eq_act _)
  · exact cert_pg.abel cert_pg_valid (tau_im _) (std_eq_act _)
  · exact cert_cm.abel cert_cm_valid (tau_im _) (std_eq_act _)
  · exact cert_pmm.abel cert_pmm_valid (tau_im _) (std_eq_act _)
  · exact cert_pmg.abel cert_pmg_valid (tau_im _) (std_eq_act _)
  · exact cert_pgg.abel cert_pgg_valid (tau_im _) (std_eq_act _)
  · exact cert_cmm.abel cert_cmm_valid (tau_im _) (std_eq_act _)
  · exact cert_p4.abel cert_p4_valid (tau_im _) (std_eq_act _)
  · exact cert_p4m.abel cert_p4m_valid (tau_im _) (std_eq_act _)
  · exact cert_p4g.abel cert_p4g_valid (tau_im _) (std_eq_act _)
  · exact cert_p3.abel cert_p3_valid (tau_im _) (std_eq_act _)
  · exact cert_p3m1.abel cert_p3m1_valid (tau_im _) (std_eq_act _)
  · exact cert_p31m.abel cert_p31m_valid (tau_im _) (std_eq_act _)
  · exact cert_p6.abel cert_p6_valid (tau_im _) (std_eq_act _)
  · exact cert_p6m.abel cert_p6m_valid (tau_im _) (std_eq_act _)

end Submission.WallpaperCatalog
