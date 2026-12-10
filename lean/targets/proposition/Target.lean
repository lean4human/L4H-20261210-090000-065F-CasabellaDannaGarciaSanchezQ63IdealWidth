import Mathlib

open scoped BigOperators

/-- The ideals with minimum zero of a numerical semigroup. -/
def casabellaQ63IsNormalizedIdeal (S : AddSubmonoid ℕ) (I : Set ℕ) : Prop :=
  0 ∈ I ∧ ∀ a ∈ I, ∀ s ∈ S, a + s ∈ I

/-- The sizes attained by antichains of normalized ideals ordered by inclusion. -/
def casabellaQ63AntichainSizes (S : AddSubmonoid ℕ) : Set ℕ :=
  {n | ∃ A : Finset (Set ℕ),
    A.card = n ∧
    (∀ I ∈ A, casabellaQ63IsNormalizedIdeal S I) ∧
    (∀ I ∈ A, ∀ J ∈ A, I ≠ J → ¬ (I ⊆ J))}

noncomputable def casabellaQ63Genus (S : AddSubmonoid ℕ) : ℕ :=
  Nat.card {n : ℕ // n ∉ S}

noncomputable def casabellaQ63ResidueGapCount (S : AddSubmonoid ℕ) (m i : ℕ) : ℕ :=
  Nat.card {n : ℕ // n ∉ S ∧ n % m = i}

/-- The middle coefficient of the product of the residue chain polynomials. -/
noncomputable def casabellaQ63ResidueUpperBound (S : AddSubmonoid ℕ) (m : ℕ) : ℕ :=
  let residuePolynomial : Polynomial ℕ :=
    ∏ i : Fin (m - 1),
      ∑ j ∈ Finset.range (casabellaQ63ResidueGapCount S m (i.val + 1) + 1),
        (Polynomial.X : Polynomial ℕ) ^ j
  residuePolynomial.coeff (casabellaQ63Genus S / 2)

/-- Explicit lower and upper bounds for the width in Question 6.3. -/
def wishpool_target_prop : Prop :=
  ∀ (S : AddSubmonoid ℕ) (m : ℕ),
    Set.Finite {n : ℕ | n ∉ S} →
    IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m →
    ∃ w : ℕ,
      IsGreatest (casabellaQ63AntichainSizes S) w ∧
      Nat.choose (m - 1) ((m - 1) / 2) ≤ w ∧
      w ≤ casabellaQ63ResidueUpperBound S m
