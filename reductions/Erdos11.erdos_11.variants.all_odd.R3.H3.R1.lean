import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R3

/-! # Singleton square obstructions: separate the small cofactors

Write a hit as n = 2^j + b p². For b ≤ B two estimates are useful. A fixed
b allows at most two positive exponents, and j ≥ 3 implies b ≡ n modulo 8.
For large B one can also sieve the cofactors using auxiliary primes dividing
2^D−1 with a common period D. This saves any fixed power of log B.

The default cutoff B = floor(L/2) always costs at most L/5 positions. The
second estimate permits larger cutoffs, subject to the same budget. It remains
to control singleton witnesses with larger cofactor. The sets may overlap. -/
-- Credit: @frank-embleton
namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H3_R1
open Finset
open scoped Classical

/-- Uniform small-cofactor estimates: an elementary bound and a sieve bound.
The window need not be the full positive exponent window. -/
def H1 : Prop := ∀ n L B : ℕ, Odd n →
  let I := Icc 1 L
  let hits := fun p : ℕ => I.filter fun j => p^2 ∣ n - 2^j
  let S := I.filter fun j => ∃ p : ℕ, p.Prime ∧ hits p = {j} ∧
    ∃ b ≤ B, n = 2^j + b*p^2
  S.card ≤ 2 + 2*((B+7)/8) ∧ ∀ A : ℕ, 2^(4*3^A) ≤ B →
    (Nat.log 2 B)^A * S.card ≤ (8*3^A)^A * (1 + 8*3^A) * B

/-- At some admissible cutoff, bound singleton positions with cofactor above B.
One can use B = floor(L/2) without the sieve, or choose any larger B for
which the explicit sieve bound is at most L/5. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 2^50 ≤ n → ¬ Squarefree (n - 1) →
  let L := Nat.log 2 n
  let I := Icc 1 L
  let hits := fun p : ℕ => I.filter fun j => p^2 ∣ n - 2^j
  ∃ B : ℕ, (B = L / 2 ∨ ∃ A : ℕ, L / 2 < B ∧ 2^(4*3^A) ≤ B ∧
    5 * ((8*3^A)^A * (1 + 8*3^A) * B) ≤ (Nat.log 2 B)^A * L) ∧
    10 * (I.filter fun j => ∃ p : ℕ, p.Prime ∧ hits p = {j} ∧
      (B+1)*p^2 ≤ n - 2^j).card ≤ 3 * L

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R3.H3 := by
  intro h1 h2 n ho large hzero
  let L := Nat.log 2 n
  let I := Icc 1 L
  let hits := fun p : ℕ => I.filter fun j => p^2 ∣ n - 2^j
  obtain ⟨B, cut, rest⟩ := h2 n ho large hzero
  let U := I.filter fun j => ∃ p : ℕ, p.Prime ∧ hits p = {j}
  let S := I.filter fun j => ∃ p : ℕ, p.Prime ∧ hits p = {j} ∧ ∃ b ≤ B, n = 2^j + b*p^2
  let T := I.filter fun j => ∃ p : ℕ, p.Prime ∧ hits p = {j} ∧ (B+1)*p^2 ≤ n - 2^j
  have sub : U ⊆ S ∪ T := by
    intro j hj
    obtain ⟨win, p, prime, single⟩ := mem_filter.mp hj
    have hit : j ∈ hits p := by rw [single]; exact mem_singleton_self _
    obtain ⟨b, hb⟩ := (mem_filter.mp hit).2
    rw [Nat.mul_comm] at hb
    rcases le_or_gt b B with small | big
    · have low : 2^j ≤ n := Nat.pow_le_of_le_log (by omega) (mem_Icc.mp win).2
      exact mem_union_left _ (mem_filter.mpr ⟨win, p, prime, single, b, small, by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨win, p, prime, single,
        hb.symm ▸ Nat.mul_le_mul_right (p^2) big⟩)
  have low : 50 ≤ L := Nat.le_log_of_pow_le (by decide) large
  have small : 5 * S.card ≤ L := by
    obtain ⟨basic, sieve⟩ := h1 n L B ho
    rcases cut with fixed | ⟨A, bigger, hb, cap⟩
    · change S.card ≤ 2 + 2*((B+7)/8) at basic
      change B = L / 2 at fixed
      omega
    · change L / 2 < B at bigger
      have pos := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ B)
      apply Nat.le_of_mul_le_mul_left _ (pow_pos pos A)
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left 5 (sieve A hb)).trans cap
  change 10 * T.card ≤ 3 * L at rest
  have both := (card_le_card sub).trans (card_union_le _ _)
  have size : I.card = L := by simp [I]
  change 2 * U.card ≤ I.card
  omega

end OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H3_R1
