import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R3_H3_R1

/-! # The small-cofactor range of the singleton estimate

Given n odd, a fixed b contributes at most two exponents j ≥ 1 to
n = 2^j + b q². For two such exponents i < j with roots x > y, we have
2^i < 4x by divisibility and 4y < 2^j by the gap between odd squares.
Thus no exponent can have both a predecessor and a successor. For j ≥ 3
all contributing b are congruent to n modulo 8.

For the logarithmic gain use the primes dividing 2^D−1, D = 2·2^k·3^A.
Each doubling supplies A+1 new primes, so after fixing the exponent mod D,
compressing the square residues saves at least 2^((A+1)k). A witness that
is itself an auxiliary prime costs only one position, by the singleton rule. -/
-- Credit: @frank-embleton
namespace E11Cofactor
open Finset
open scoped Classical

theorem odd_parts {n b q j : ℕ} (hn : Odd n) (hj : 0 < j) (h : n = 2^j + b*q^2) :
    Odd b ∧ Odd q := by
  have ev : Even (2^j : ℕ) := even_two.pow_of_ne_zero hj.ne'
  rw [h, Nat.add_comm, Nat.odd_add] at hn
  simpa only [Nat.odd_mul, Nat.odd_pow_iff (by decide : 2 ≠ 0)] using hn.mpr ev

/-- Of the two factors x+y and x−y, one is twice an odd number. -/
theorem dyadic_bound {x y i : ℕ} (hx : Odd x) (hy : Odd y) (lt : y < x)
    (dv : 2^i ∣ x^2 - y^2) : 2^i ≤ 2*(x+y) := by
  rw [Nat.sq_sub_sq] at dv
  have alt : Odd ((x+y)/2) ∨ Odd ((x-y)/2) := by
    rw [Nat.odd_iff] at hx hy
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  rcases alt with a | b
  · have eq : x+y = (x+y)/2 * 2 := by
      rw [Nat.odd_iff] at hx hy
      omega
    have div : 2^i ∣ (x+y)/2 * (2*(x-y)) := by rwa [← mul_assoc, ← eq]
    have bound := Nat.le_of_dvd (by omega : 0 < 2*(x-y))
      (((Nat.coprime_two_left.mpr a).pow_left i).dvd_of_dvd_mul_left div)
    omega
  · have eq : x-y = 2*((x-y)/2) := by
      rw [Nat.odd_iff] at hx hy
      omega
    have div : 2^i ∣ ((x+y)*2) * ((x-y)/2) := by rwa [mul_assoc, ← eq]
    have bound := Nat.le_of_dvd (by omega : 0 < (x+y)*2)
      (((Nat.coprime_two_left.mpr b).pow_left i).dvd_of_dvd_mul_right div)
    omega

theorem separate {n b i j x y : ℕ} (hn : Odd n) (hi : 0 < i) (lt : i < j)
    (hx : n = 2^i + b*x^2) (hy : n = 2^j + b*y^2) :
    2^i < 4*x ∧ 4*y < 2^j := by
  obtain ⟨hb, ox⟩ := odd_parts hn hi hx
  have oy := (odd_parts hn (hi.trans lt) hy).2
  have grow := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have yx : y < x := by
    by_contra! h
    have := Nat.mul_le_mul_left b (Nat.pow_le_pow_left h 2)
    omega
  have eq : b*(x^2-y^2) = 2^j-2^i := by rw [Nat.mul_sub]; omega
  constructor
  · have dv : 2^i ∣ b*(x^2-y^2) := eq.symm ▸ Nat.dvd_sub (Nat.pow_dvd_pow 2 lt.le) (dvd_refl _)
    have lo := dyadic_bound ox oy yx (((Nat.coprime_two_left.mpr hb).pow_left i).dvd_of_dvd_mul_left dv)
    omega
  · have gap : y+2 ≤ x := by rw [Nat.odd_iff] at ox oy; omega
    have bound : 4*y < x^2-y^2 := by
      have := Nat.pow_le_pow_left gap 2
      rw [show (y+2)^2 = y^2+4*y+4 by ring] at this
      omega
    exact bound.trans_le ((Nat.le_mul_of_pos_left _ hb.pos).trans
      (eq.le.trans (Nat.sub_le _ _)))

noncomputable def fiber (n b L : ℕ) :=
  (Icc 1 L).filter fun j => ∃ q : ℕ, n = 2^j + b*q^2

theorem fixed_cofactor (n b L : ℕ) (hn : Odd n) : (fiber n b L).card ≤ 2 := by
  have no3 (i j k : ℕ) (hi : i ∈ fiber n b L) (hj : j ∈ fiber n b L)
      (hk : k ∈ fiber n b L) (ij : i < j) (jk : j < k) : False := by
    obtain ⟨wi, x, hx⟩ := mem_filter.mp hi
    obtain ⟨wj, y, hy⟩ := mem_filter.mp hj
    obtain ⟨_, z, hz⟩ := mem_filter.mp hk
    exact (separate hn (mem_Icc.mp wi).1 ij hx hy).2.not_ge
      (separate hn (mem_Icc.mp wj).1 jk hy hz).1.le
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := two_lt_card_iff.mp h
  rcases lt_or_gt_of_ne ij with a | a
  · rcases lt_or_gt_of_ne jk with b' | b'
    · exact no3 i j k hi hj hk a b'
    rcases lt_or_gt_of_ne ik with c | c
    · exact no3 i k j hi hk hj c b'
    · exact no3 k i j hk hi hj c a
  · rcases lt_or_gt_of_ne ik with b' | b'
    · exact no3 j i k hj hi hk a b'
    rcases lt_or_gt_of_ne jk with c | c
    · exact no3 j k i hj hk hi c b'
    · exact no3 k j i hk hj hi c a

theorem odd_square {q : ℕ} (hq : Odd q) : q^2 ≡ 1 [MOD 8] := by
  have hm : q%8 = 1 ∨ q%8 = 3 ∨ q%8 = 5 ∨ q%8 = 7 := by rw [Nat.odd_iff] at hq; omega
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  rcases hm with h | h | h | h <;> rw [h]

theorem phase {n b q j : ℕ} (hn : Odd n) (hj : 3 ≤ j) (eq : n = 2^j + b*q^2) :
    b ≡ n [MOD 8] := by
  have qodd := (odd_parts hn (by omega) eq).2
  have pe : 2^j ≡ 0 [MOD 8] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 hj)
  rw [eq]
  simpa only [Nat.zero_add, mul_one] using (pe.add ((odd_square qodd).mul_left b)).symm

theorem small_cofactors (n L B : ℕ) (hn : Odd n) :
    ((Icc 1 L).filter fun j => ∃ b q : ℕ, b ≤ B ∧ n = 2^j + b*q^2).card ≤
      2 + 2*((B+7)/8) := by
  let S := (range (B+1)).filter fun b => b ≡ n [MOD 8]
  have cap : S.card ≤ (B+7)/8 := by
    unfold S
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by decide : 0 < 8)]
    rw [Nat.odd_iff] at hn
    split <;> omega
  have sub : (Icc 1 L).filter (fun j => ∃ b q : ℕ, b ≤ B ∧ n = 2^j + b*q^2) ⊆
      Icc 1 2 ∪ S.biUnion (fun b => fiber n b L) := by
    intro j hj
    obtain ⟨win, b, q, hb, eq⟩ := mem_filter.mp hj
    rcases le_or_gt j 2 with small | big
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp win).1, small⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le hb), phase hn big eq⟩, mem_filter.mpr ⟨win, q, eq⟩⟩)
  have each : (∑ b ∈ S, (fiber n b L).card) ≤ S.card * 2 := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul S (fun b => (fiber n b L).card)
      2 (fun b _ => fixed_cofactor n b L hn)
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans each) _))
  rw [Nat.card_Icc] at bound
  omega

end E11Cofactor

/- Auxiliary sieve primes with a common period. Each doubling of the period
supplies at least A+1 fresh primes, by factoring a sum of two cubes A times. -/
namespace E11Sieve
open Finset

theorem factor_count_mul {x y : ℕ} (co : x.Coprime y) :
    (x*y).primeFactors.card = x.primeFactors.card + y.primeFactors.card := by
  rw [co.primeFactors_mul, card_union_of_disjoint co.disjoint_primeFactors]

/-- The extra cubic factor is nontrivial and coprime to the old factor:
a common prime would have to be three, but x ≡ 1 (mod 3). -/
theorem cube_step {x : ℕ} (large : 1 < x) (h : x ≡ 1 [MOD 3]) :
    (x+1).primeFactors.card + 1 ≤ (x^3+1).primeFactors.card := by
  let y := x*(x-1)+1
  have big : 1 < y := by unfold y; have : 0 < x*(x-1) := Nat.mul_pos (by omega) (by omega); omega
  have prod : x^3+1 = (x+1)*y := by
    change x^3+1 = (x+1)*(x*(x-1)+1)
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le large.le
    rw [Nat.add_comm 1 z, Nat.add_sub_cancel]
    ring
  have co : (x+1).Coprime y := by
    apply Nat.coprime_of_dvd
    intro p pp hp hq
    have rel : y + 2*(x+1) = x*(x+1) + 3 := by
      unfold y
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le large.le
      rw [Nat.add_comm 1 z, Nat.add_sub_cancel]
      ring
    have dvd : p ∣ 3 := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp x)).mpr
      rw [← rel]
      exact dvd_add hq (dvd_mul_of_dvd_right hp 2)
    have eq := (Nat.dvd_prime Nat.prime_three).mp dvd |>.resolve_left pp.ne_one
    subst p
    have hm := Nat.mod_eq_of_modEq h (by decide)
    omega
  rw [prod, factor_count_mul co]
  exact Nat.add_le_add_left (card_pos.mpr (Nat.nonempty_primeFactors.mpr big)) _

theorem cube_count (x A : ℕ) (large : 1 < x) (h : x ≡ 1 [MOD 3]) :
    A+1 ≤ (x^(3^A)+1).primeFactors.card := by
  induction A with
  | zero =>
    rw [pow_zero, pow_one]
    exact card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  | succ a ih =>
    rw [pow_succ 3 a, pow_mul]
    exact (Nat.succ_le_succ ih).trans (cube_step (one_lt_pow₀ large (by positivity))
      (by simpa using h.pow (3^a)))

/-- A common period and the set of all prime divisors of the associated Mersenne number. -/
def period (A k : ℕ) := 2 * 2^k * 3^A

def primes (A k : ℕ) := (2^period A k - 1).primeFactors

theorem period_pos (A k : ℕ) : 0 < period A k := by unfold period; positivity

theorem doubling (A k : ℕ) :
    (primes A k).card + (A+1) ≤ (primes A (k+1)).card := by
  let x := 2^period A k
  have hx : 1 < x := one_lt_pow₀ (by decide) (period_pos A k).ne'
  have he : Even x := even_two.pow_of_ne_zero (period_pos A k).ne'
  have co : (x-1).Coprime (x+1) := by
    apply Nat.coprime_of_dvd
    intro p pp hp hq
    have hd : p ∣ 2 := by
      rw [show 2 = (x+1)-(x-1) by omega]
      exact Nat.dvd_sub hq hp
    have eq := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left pp.ne_one
    subst p
    rw [Nat.even_iff] at he
    omega
  have step : (2:ℕ)^period A (k+1)-1 = (x-1)*(x+1) := by
    rw [show period A (k+1) = period A k * 2 by unfold period; rw [pow_succ]; ring, pow_mul]
    change x^2-1 = _
    simpa [Nat.mul_comm] using Nat.sq_sub_sq x 1
  have many : A+1 ≤ (x+1).primeFactors.card := by
    unfold x period
    rw [pow_mul, pow_mul]
    have hm : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    exact cube_count _ A (one_lt_pow₀ (by decide) (by positivity)) (by simpa using hm.pow (2^k))
  unfold primes
  rw [step, factor_count_mul co]
  exact Nat.add_le_add_left many _

theorem many_primes (A k : ℕ) : (A+1)*k ≤ (primes A k).card := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ]; exact (Nat.add_le_add_right ih _).trans (doubling A k)

theorem product_small (A k : ℕ) : (∏ r ∈ primes A k, r) < 2 ^ period A k := by
  have h : 1 < (2:ℕ)^period A k := one_lt_pow₀ (by decide) (period_pos A k).ne'
  exact (Nat.le_of_dvd (by omega : 0 < 2^period A k - 1) (Nat.prod_primeFactors_dvd _)).trans_lt
    (by omega)

theorem prime_period {A k r : ℕ} (hr : r ∈ primes A k) :
    r.Prime ∧ (2:ℕ)^period A k ≡ 1 [MOD r] := by
  have h : 1 < (2:ℕ)^period A k := one_lt_pow₀ (by decide) (period_pos A k).ne'
  exact ⟨Nat.prime_of_mem_primeFactors hr,
    ((Nat.modEq_iff_dvd' h.le).mpr (Nat.dvd_of_mem_primeFactors hr)).symm⟩

end E11Sieve

/- Simultaneous compression of square residues at the prime divisors of 2^D−1.
A phase modulo D, a half-residue per prime and a quotient determine the cofactor.
The argument does not assume that any of the witnesses are mutually coprime. -/
namespace E11Sieve
open Finset E11Cofactor
open scoped Classical

def rad (S : Finset ℕ) := ∏ r ∈ S, r

theorem combine {a b : ℕ} (S : Finset ℕ) (pr : ∀ r ∈ S, r.Prime)
    (h : ∀ r ∈ S, a ≡ b [MOD r]) : a ≡ b [MOD rad S] := by
  induction S using Finset.induction_on with
  | empty => simp [rad, Nat.ModEq, Nat.mod_one]
  | @insert p S hp ih =>
    have cop : p.Coprime (rad S) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (pr p (mem_insert_self _ _)) (pr q (mem_insert_of_mem hq))).mpr
        (fun e => hp (e ▸ hq))
    rw [show rad (insert p S) = p * rad S from prod_insert hp,
      ← Nat.modEq_and_modEq_iff_modEq_mul cop]
    exact ⟨h p (mem_insert_self _ _), ih (fun q hq => pr q (mem_insert_of_mem hq))
      (fun q hq => h q (mem_insert_of_mem hq))⟩

/-- The nonzero square residues are represented by 1 through floor(r/2). -/
theorem half_residue {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (ne : r ≠ p) :
    ∃ c : Fin (r/2), p^2 ≡ (c.val+1)^2 [MOD r] := by
  let u := p % r
  have hu : u < r := Nat.mod_lt p hr.pos
  have pos : u ≠ 0 := fun h => ne (((Nat.dvd_prime hp).mp
    (Nat.dvd_of_mod_eq_zero h)).resolve_left hr.ne_one)
  have init : p^2 ≡ u^2 [MOD r] := (Nat.mod_modEq p r).symm.pow 2
  rcases le_or_gt u (r/2) with small | big
  · exact ⟨⟨u-1, by omega⟩, by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ u)] using init⟩
  · have eq : u^2 ≡ (r-u)^2 [MOD r] := by
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r-u ≤ u) 2)).mpr
      rw [Nat.sq_sub_sq, Nat.add_sub_of_le hu.le]
      exact dvd_mul_right _ _
    exact ⟨⟨r-u-1, by omega⟩, by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r-u)] using init.trans eq⟩

theorem reduce_exponent {D r : ℕ} (h : (2:ℕ)^D ≡ 1 [MOD r]) (j : ℕ) :
    2^j ≡ 2^(j%D) [MOD r] := by
  have v := (h.pow (j/D)).mul_left (2^(j%D))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at v

/-- A code needs only about 1/2^|S| of the naively possible CRT residues. -/
abbrev Code (D B : ℕ) (S : Finset ℕ) :=
  Fin D × Fin (B / rad S + 1) × ((r : ↥S) → Fin (r.val/2))

theorem code_card {D B : ℕ} {S : Finset ℕ} (small : rad S ≤ B) :
    2^S.card * Fintype.card (Code D B S) ≤ 2*D*B := by
  have count : 2^S.card * (∏ r ∈ S, r/2) ≤ rad S := by
    rw [← prod_const (s := S) (b := (2:ℕ)), ← prod_mul_distrib]
    exact prod_le_prod' fun r _ => Nat.mul_div_le r 2
  have cnt : (B / rad S + 1) * rad S ≤ 2*B := by
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self B _) small
  simp only [Code, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  rw [prod_coe_sort S (fun r : ℕ => r/2)]
  calc
    _ = D * ((B/rad S+1) * (2^S.card * (∏ r ∈ S, r/2))) := by ring
    _ ≤ D * (2*B) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ count).trans cnt)
    _ = 2*D*B := by ring

def Encodes (n : ℕ) {D B : ℕ} {S : Finset ℕ} (c : Code D B S) (j b : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ n = 2^j + b*p^2 ∧ j%D = c.1.val ∧
    b/rad S = c.2.1.val ∧ ∀ r : ↥S, p^2 ≡ ((c.2.2 r).val+1)^2 [MOD r.val]

theorem encode {D B n j b p : ℕ} {S : Finset ℕ} (hd : 0 < D)
    (pr : ∀ r ∈ S, r.Prime) (hp : p.Prime) (away : p ∉ S)
    (hb : b ≤ B) (eq : n = 2^j + b*p^2) : ∃ c : Code D B S, Encodes n c j b := by
  have choices (r : ↥S) := half_residue (pr r r.property) hp
    (show r.val ≠ p from fun h => away (h ▸ r.property))
  choose f hf using choices
  exact ⟨(⟨j%D, Nat.mod_lt _ hd⟩, ⟨b / rad S, Nat.lt_succ_of_le (Nat.div_le_div_right hb)⟩, f),
    p, hp, away, eq, rfl, rfl, hf⟩

/-- Compare two representations directly, so no inverse in a residue field is needed. -/
theorem unique_cofactor {D B n i j a b : ℕ} {S : Finset ℕ}
    (pr : ∀ r ∈ S, r.Prime ∧ 2^D ≡ 1 [MOD r]) (c : Code D B S)
    (h : Encodes n c i a) (g : Encodes n c j b) : a = b := by
  obtain ⟨p, pp, pn, eq1, ic, ac, pc⟩ := h
  obtain ⟨q, _, _, eq2, jc, bc, qc⟩ := g
  apply (Nat.ext_div_modEq_iff (rad S) a b).mpr
  refine ⟨ac.trans bc.symm, combine S (fun r hr => (pr r hr).1) ?_⟩
  intro r hr
  obtain ⟨rp, power⟩ := pr r hr
  have cop := (Nat.coprime_primes rp pp).mpr (show r ≠ p from fun e => pn (e ▸ hr))
  have ex : 2^i ≡ 2^j [MOD r] := by
    have h1 := reduce_exponent power i
    rw [ic, ← jc] at h1
    exact h1.trans (reduce_exponent power j).symm
  have same : 2^i + a*p^2 ≡ 2^j + b*q^2 [MOD r] := by rw [← eq1, ← eq2]
  have sq : q^2 ≡ p^2 [MOD r] := (qc ⟨r, hr⟩).trans (pc ⟨r, hr⟩).symm
  exact Nat.ModEq.cancel_right_of_coprime (cop.pow_right 2).gcd_eq_one
    ((ex.add_left_cancel same).trans (sq.mul_left b))

noncomputable def remote (n L B : ℕ) (S : Finset ℕ) := (Icc 1 L).filter fun j =>
  ∃ b p : ℕ, b ≤ B ∧ p.Prime ∧ p ∉ S ∧ n = 2^j + b*p^2

theorem remote_count {D B n : ℕ} (hn : Odd n) (L : ℕ) {S : Finset ℕ} (hd : 0 < D)
    (pr : ∀ r ∈ S, r.Prime ∧ 2^D ≡ 1 [MOD r]) (small : rad S ≤ B) :
    2^S.card * (remote n L B S).card ≤ 4*D*B := by
  let U := (univ : Finset (Code D B S))
  let F := fun c : Code D B S => (Icc 1 L).filter fun j => ∃ b, Encodes n c j b
  have sub : remote n L B S ⊆ U.biUnion F := by
    intro j hj
    obtain ⟨win, b, p, hb, hp, away, eq⟩ := mem_filter.mp hj
    obtain ⟨c, hc⟩ := encode hd (fun r hr => (pr r hr).1) hp away hb eq
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨win, b, hc⟩⟩
  have cost (c : Code D B S) (_ : c ∈ U) : (F c).card ≤ 2 := by
    by_cases h : (F c).Nonempty
    · obtain ⟨i, hi⟩ := h
      obtain ⟨_, a, ha⟩ := mem_filter.mp hi
      refine (card_le_card (show F c ⊆ fiber n a L from ?_)).trans (fixed_cofactor n a L hn)
      intro j hj
      obtain ⟨win, b, hb⟩ := mem_filter.mp hj
      have eq := unique_cofactor pr c ha hb
      obtain ⟨q, _, _, rep, _⟩ := hb
      exact mem_filter.mpr ⟨win, q, eq.symm ▸ rep⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  have cnt := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul U (fun c => (F c).card) 2 cost))
  rw [smul_eq_mul, show U.card = Fintype.card (Code D B S) from card_univ] at cnt
  refine (Nat.mul_le_mul_left _ cnt).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right 2 (code_card small)).trans (le_of_eq (by ring))

end E11Sieve

/- Uniform pointwise estimates for singleton prime-square hits with bounded cofactor.
The window and the odd input are arbitrary; all constants depend only on A. -/
namespace E11Sieve
open Finset
open scoped Classical

def hits (n L p : ℕ) := (Icc 1 L).filter fun j => p^2 ∣ n - 2^j

noncomputable def small (n L B : ℕ) := (Icc 1 L).filter fun j =>
  ∃ p : ℕ, p.Prime ∧ hits n L p = {j} ∧ ∃ b ≤ B, n = 2^j + b*p^2

theorem separate_aux (n L B : ℕ) (S : Finset ℕ) :
    (small n L B).card ≤ S.card + (remote n L B S).card := by
  let E := fun p => if (hits n L p).card = 1 then hits n L p else ∅
  have cap (p : ℕ) (_ : p ∈ S) : (E p).card ≤ 1 := by unfold E; split <;> simp_all
  have sub : small n L B ⊆ S.biUnion E ∪ remote n L B S := by
    intro j hj
    obtain ⟨w, p, prime, hit, b, hb, eq⟩ := mem_filter.mp hj
    by_cases h : p ∈ S
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,h,by simp [E,hit]⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨w,b,p,hb,prime,h,eq⟩)
  have exc : (S.biUnion E).card ≤ S.card := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul S (fun p => (E p).card) 1 cap
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right exc _))

theorem prime_count_le (A k : ℕ) : (primes A k).card ≤ period A k := by
  have lower : (2:ℕ)^(primes A k).card ≤ rad (primes A k) :=
    pow_card_le_prod _ id 2 fun _ hr => (prime_period hr).1.two_le
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lower.trans_lt (product_small A k))).le

/-- A finite estimate using an arbitrary cubing parameter and number of doublings. -/
theorem dyadic_saving (A k n L B : ℕ) (hn : Odd n) (big : 2^(2 * period A k) ≤ B) :
    (2^k)^A * (small n L B).card ≤ (1 + 8*3^A) * B := by
  let S := primes A k
  let D := period A k
  have lo : A*k ≤ S.card := (Nat.mul_le_mul_right k (Nat.le_succ A)).trans (many_primes A k)
  have hi : S.card ≤ D := prime_count_le A k
  have f : (2^k)^A ≤ (2:ℕ)^D := by
    rw [← pow_mul, Nat.mul_comm k A]
    exact Nat.pow_le_pow_right (by decide) (lo.trans hi)
  have cash : (2:ℕ)^D * 2^D ≤ B := by
    rw [← pow_add, ← two_mul]
    exact big
  have exc : (2^k)^A * S.card ≤ B := by
    have bound : S.card ≤ 2^D := hi.trans Nat.lt_two_pow_self.le
    exact (Nat.mul_le_mul f bound).trans cash
  have sm : rad S ≤ B := (product_small A k).le.trans
    ((Nat.le_mul_of_pos_right (2^D) (by positivity : 0 < (2:ℕ)^D)).trans cash)
  have base : 2^S.card * (remote n L B S).card ≤ 4*D*B :=
    remote_count hn L (period_pos A k) (fun _ hr => prime_period hr) sm
  have remain : (2^k)^A * (remote n L B S).card ≤ 8*3^A * B := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : (0:ℕ) < 2^k)
    calc
      _ = 2^((A+1)*k) * (remote n L B S).card := by
        rw [← mul_assoc, ← pow_succ', ← pow_mul, Nat.mul_comm k (A+1)]
      _ ≤ 2^S.card * (remote n L B S).card := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (many_primes A k))
      _ ≤ 4*D*B := base
      _ = _ := by unfold D period; ring
  refine (Nat.mul_le_mul_left _ (separate_aux n L B S)).trans ?_
  rw [mul_add, add_mul, one_mul]
  exact Nat.add_le_add exc remain

theorem log_scale {C B : ℕ} (hc : 0 < C) (hb : 2^C ≤ B) :
    ∃ k : ℕ, 2^(C*2^k) ≤ B ∧ Nat.log 2 B ≤ (2*C)*2^k := by
  let T := Nat.log 2 B
  have low : C ≤ T := Nat.le_log_of_pow_le (by decide) hb
  have pos : 0 < T/C := Nat.div_pos low hc
  let k := Nat.log 2 (T/C)
  refine ⟨k, ?_, ?_⟩
  · have le : C * 2^k ≤ T := (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pos.ne')).trans
      (Nat.mul_div_le T C)
    exact Nat.pow_le_of_le_log (ne_of_gt ((by positivity : 0 < (2:ℕ)^C).trans_le hb)) le
  · have lt : T/C < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have step : T < 2^(k+1) * C := lt_of_not_ge fun h => lt.not_ge ((Nat.le_div_iff_mul_le hc).mpr h)
    exact step.le.trans (le_of_eq (by rw [pow_succ]; ring))

/-- An arbitrary power of the logarithm is saved, uniformly in n and L.
In particular all singleton positions with cofactor O(L) occupy o(L). -/
theorem cofactor_log_saving (A n L B : ℕ) (hn : Odd n) (hb : 2^(4*3^A) ≤ B) :
    (Nat.log 2 B)^A * (small n L B).card ≤ (8*3^A)^A * (1 + 8*3^A) * B := by
  obtain ⟨k, low, high⟩ := log_scale (by positivity : 0 < 4*3^A) hb
  rw [show 4*3^A*2^k = 2*period A k by unfold period; ring] at low
  rw [show 2*(4*3^A) = 8*3^A by ring] at high
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high A)).trans ?_
  rw [mul_pow, mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left _ (dyadic_saving A k n L B hn low)

end E11Sieve

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H3_R1.H1 := by
  classical
  intro n L B hn
  refine ⟨?_, fun A hb => E11Sieve.cofactor_log_saving A n L B hn hb⟩
  refine le_trans (Finset.card_le_card ?_) (E11Cofactor.small_cofactors n L B hn)
  intro j hj
  obtain ⟨win, p, _, _, b, hb, eq⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨win, b, p, hb, eq⟩
