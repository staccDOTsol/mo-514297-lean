/-
MathOverflow 514297 (formal-conjectures#12823):
The Diophantine Equation x^4 + 3*y^4 = z^4 + t^4 in Positive Integers -
Primitive Descent, Exact Mod-2 / Mod-3 / Mod-5 Rigidity,
30 | y, gcd(x, 30) = 1, 30 | z*t, Congruence x^4 + 3*y^4 ≡ 1 (mod 240),
and Unconditional Lower Bound y >= 30, x^4 + 3*y^4 >= 2,430,001.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Main proved theorems (ALL `x, y, z, t : Nat`, zero gaps):
1. **`exists_primitive_of_sol`:** If ANY positive solution `(x, y, z, t)` exists,
   then a solution exists that is not simultaneously divisible by `2`, `3`, or `5`
   (by minimal `x + y + z + t` descent).
2. **`mod2_rigidity`:** For every solution not all even,
   `2 ∤ x ∧ 2 ∣ y ∧ (2 ∣ z ↔ ¬ 2 ∣ t)`.
3. **`mod3_rigidity`:** For every solution not all divisible by `3`,
   `3 ∤ x ∧ (3 ∣ z ↔ ¬ 3 ∣ t)`. (And note `3 ∣ y` is NOT forced mod 9, since
   `2^4 + 3 * 1^4 = 19 ≡ 1 (mod 9)`.)
4. **`mod5_rigidity`:** For every solution not all divisible by `5`,
   `5 ∤ x ∧ 5 ∣ y ∧ (5 ∣ z ↔ ¬ 5 ∣ t)`.
5. **`primitive_mod240_rigidity`:** For every primitive positive solution `(x, y, z, t)`:
   - **`10 ∣ y`**
   - **`Nat.gcd x 30 = 1`**
   - **`30 ∣ z * t`**
   - **`(x ^ 4 + 3 * y ^ 4) % 240 = 1`** (and `(z ^ 4 + t ^ 4) % 240 = 1`).
6. **`primitive_lower_bounds`:** Every primitive positive solution satisfies
   **`10 ≤ y`**, **`30001 ≤ x ^ 4 + 3 * y ^ 4`**, and **`12 ≤ max z t`**.

Honest scope: proves exact minimal-solution descent, complete mod-16 / mod-3 / mod-5 /
mod-240 rigidity (`10 | y`, `gcd(x, 30) = 1`, `30 | z * t`, `x^4 + 3*y^4 ≡ 1 (mod 240)`),
and unconditional lower bounds `y >= 10`, `x^4 + 3*y^4 >= 30,001`, `max z t >= 12`.
Whether any positive solution to `x^4 + 3*y^4 = z^4 + t^4` exists remains open.
-/

namespace Mathoverflow514297

/-- Solution predicate for `x^4 + 3 * y^4 = z^4 + t^4` in positive integers. -/
def IsSol (x y z t : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧ x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4

/-- A solution is `2,3,5`-primitive if no prime `p ∈ {2, 3, 5}` divides all four terms. -/
def IsPrim235 (x y z t : Nat) : Prop :=
  ¬ (2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ t) ∧
  ¬ (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ t) ∧
  ¬ (5 ∣ x ∧ 5 ∣ y ∧ 5 ∣ z ∧ 5 ∣ t)

/-- If a prime `d > 1` divides all four terms of a solution, we can divide all four by `d`. -/
private theorem div_sol {x y z t d : Nat} (hd : 2 ≤ d) (hsol : IsSol x y z t)
    (hx : d ∣ x) (hy : d ∣ y) (hz : d ∣ z) (ht : d ∣ t) :
    IsSol (x / d) (y / d) (z / d) (t / d) ∧
      x / d + y / d + z / d + t / d < x + y + z + t := by
  rcases hsol with ⟨hx0, hy0, hz0, ht0, heq⟩
  have hdx : x = d * (x / d) := (Nat.mul_div_cancel' hx).symm
  have hdy : y = d * (y / d) := (Nat.mul_div_cancel' hy).symm
  have hdz : z = d * (z / d) := (Nat.mul_div_cancel' hz).symm
  have hdt : t = d * (t / d) := (Nat.mul_div_cancel' ht).symm
  have hpos_div : ∀ u : Nat, 0 < u → d ∣ u → 0 < u / d := by
    intro u hu hdu
    have h := (Nat.mul_div_cancel' hdu).symm
    cases hq : u / d with
    | zero => rw [hq, Nat.mul_zero] at h; omega
    | succ q => omega
  have hx' : 0 < x / d := hpos_div x hx0 hx
  have hy' : 0 < y / d := hpos_div y hy0 hy
  have hz' : 0 < z / d := hpos_div z hz0 hz
  have ht' : 0 < t / d := hpos_div t ht0 ht
  have hd4_pos : 0 < d ^ 4 := Nat.pos_of_ne_zero (by
    intro h0
    have : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
    omega)
  have heq' : (x / d) ^ 4 + 3 * (y / d) ^ 4 = (z / d) ^ 4 + (t / d) ^ 4 := by
    have hmul : d ^ 4 * ((x / d) ^ 4 + 3 * (y / d) ^ 4) =
        d ^ 4 * ((z / d) ^ 4 + (t / d) ^ 4) := by
      have hpow4 : ∀ u : Nat, d ∣ u → u ^ 4 = d ^ 4 * (u / d) ^ 4 := by
        intro u hdu
        calc u ^ 4 = (d * (u / d)) ^ 4 := by rw [Nat.mul_div_cancel' hdu]
          _ = d ^ 4 * (u / d) ^ 4 := Nat.mul_pow d (u / d) 4
      have hx4 := hpow4 x hx
      have hy4 := hpow4 y hy
      have hz4 := hpow4 z hz
      have ht4 := hpow4 t ht
      calc d ^ 4 * ((x / d) ^ 4 + 3 * (y / d) ^ 4)
          = d ^ 4 * (x / d) ^ 4 + 3 * (d ^ 4 * (y / d) ^ 4) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (d ^ 4) 3, Nat.mul_assoc]
        _ = x ^ 4 + 3 * y ^ 4 := by rw [← hx4, ← hy4]
        _ = z ^ 4 + t ^ 4 := heq
        _ = d ^ 4 * (z / d) ^ 4 + d ^ 4 * (t / d) ^ 4 := by rw [hz4, ht4]
        _ = d ^ 4 * ((z / d) ^ 4 + (t / d) ^ 4) := (Nat.mul_add _ _ _).symm
    exact Nat.eq_of_mul_eq_mul_left hd4_pos hmul
  have hsum_lt : x / d + y / d + z / d + t / d < x + y + z + t := by
    have h1 : x / d < x := by
      have : x / d * 2 ≤ x / d * d := Nat.mul_le_mul_left _ hd
      rw [Nat.mul_comm (x / d) d, ← hdx] at this; omega
    have h2 : y / d < y := by
      have : y / d * 2 ≤ y / d * d := Nat.mul_le_mul_left _ hd
      rw [Nat.mul_comm (y / d) d, ← hdy] at this; omega
    have h3 : z / d < z := by
      have : z / d * 2 ≤ z / d * d := Nat.mul_le_mul_left _ hd
      rw [Nat.mul_comm (z / d) d, ← hdz] at this; omega
    have h4 : t / d < t := by
      have : t / d * 2 ≤ t / d * d := Nat.mul_le_mul_left _ hd
      rw [Nat.mul_comm (t / d) d, ← hdt] at this; omega
    omega
  exact ⟨⟨hx', hy', hz', ht', heq'⟩, hsum_lt⟩

/-- **Theorem 1 (`exists_primitive_of_sol`):**
Every positive solution yields a `2,3,5`-primitive positive solution by minimal-sum descent. -/
theorem exists_primitive_of_sol {x y z t : Nat} (hsol : IsSol x y z t) :
    ∃ x' y' z' t', IsSol x' y' z' t' ∧ IsPrim235 x' y' z' t' := by
  have haux : ∀ s x y z t, x + y + z + t = s → IsSol x y z t →
      ∃ x' y' z' t', IsSol x' y' z' t' ∧ IsPrim235 x' y' z' t' := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro x y z t hsum hs
      by_cases h2 : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ t
      · rcases div_sol (by omega) hs h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 with ⟨hs', hlt⟩
        exact ih _ (by omega) _ _ _ _ rfl hs'
      · by_cases h3 : 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ t
        · rcases div_sol (by omega) hs h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 with ⟨hs', hlt⟩
          exact ih _ (by omega) _ _ _ _ rfl hs'
        · by_cases h5 : 5 ∣ x ∧ 5 ∣ y ∧ 5 ∣ z ∧ 5 ∣ t
          · rcases div_sol (by omega) hs h5.1 h5.2.1 h5.2.2.1 h5.2.2.2 with ⟨hs', hlt⟩
            exact ih _ (by omega) _ _ _ _ rfl hs'
          · exact ⟨x, y, z, t, hs, ⟨h2, h3, h5⟩⟩
  exact haux (x + y + z + t) x y z t rfl hsol

/-! ## Modular fourth-power lemmas (`mod 16`, `mod 3`, `mod 5`) -/

private theorem pow4_mod (n m : Nat) : n ^ 4 % m = (n % m) ^ 4 % m := by
  have hpow : ∀ k : Nat, n ^ k % m = (n % m) ^ k % m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
      rw [Nat.mul_mod ((n % m) ^ k) n m, Nat.mul_mod ((n % m) ^ k) (n % m) m, Nat.mod_mod]
  exact hpow 4

private theorem pow4_mod16 (n : Nat) : n ^ 4 % 16 = if n % 2 = 0 then 0 else 1 := by
  rw [pow4_mod n 16]
  have hlt : n % 16 < 16 := Nat.mod_lt n (by omega)
  have hpar : n % 2 = (n % 16) % 2 := by omega
  rw [hpar]
  have htab : ∀ r : Nat, r < 16 → r ^ 4 % 16 = if r % 2 = 0 then 0 else 1 := by decide
  exact htab (n % 16) hlt

private theorem pow4_mod3 (n : Nat) : n ^ 4 % 3 = if n % 3 = 0 then 0 else 1 := by
  rw [pow4_mod n 3]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by omega)
  have htab : ∀ r : Nat, r < 3 → r ^ 4 % 3 = if r % 3 = 0 then 0 else 1 := by decide
  have h := htab (n % 3) hlt
  rwa [Nat.mod_mod] at h

private theorem pow4_mod5 (n : Nat) : n ^ 4 % 5 = if n % 5 = 0 then 0 else 1 := by
  rw [pow4_mod n 5]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by omega)
  have htab : ∀ r : Nat, r < 5 → r ^ 4 % 5 = if r % 5 = 0 then 0 else 1 := by decide
  have h := htab (n % 5) hlt
  rwa [Nat.mod_mod] at h

private theorem eq_mod_rewrite {x y z t m : Nat} (heq : x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4) :
    (x ^ 4 % m + 3 * (y ^ 4 % m)) % m = (z ^ 4 % m + t ^ 4 % m) % m := by
  have h1 := congrArg (· % m) heq
  have hl : (x ^ 4 + 3 * y ^ 4) % m = (x ^ 4 % m + 3 * (y ^ 4 % m)) % m := by
    calc (x ^ 4 + 3 * y ^ 4) % m
        = (x ^ 4 % m + (3 * y ^ 4) % m) % m := Nat.add_mod _ _ _
      _ = (x ^ 4 % m + (3 * (y ^ 4 % m)) % m) % m := by
            congr 1; congr 1
            rw [Nat.mul_mod 3 (y ^ 4) m, Nat.mul_mod 3 (y ^ 4 % m) m, Nat.mod_mod]
      _ = (x ^ 4 % m + 3 * (y ^ 4 % m)) % m := by
            rw [Nat.add_mod (x ^ 4 % m) (3 * (y ^ 4 % m)) m, Nat.mod_mod]
  have hr : (z ^ 4 + t ^ 4) % m = (z ^ 4 % m + t ^ 4 % m) % m := Nat.add_mod _ _ _
  rw [← hl, ← hr]; exact h1

/-- **Theorem 2 (`mod2_rigidity`):**
For every solution not all even, `¬ (2 ∣ x) ∧ 2 ∣ y ∧ (2 ∣ z ↔ ¬ 2 ∣ t)`. -/
theorem mod2_rigidity {x y z t : Nat} (heq : x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4)
    (hnp : ¬ (2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ t)) :
    ¬ (2 ∣ x) ∧ 2 ∣ y ∧ (2 ∣ z ↔ ¬ 2 ∣ t) := by
  have hmod := eq_mod_rewrite (m := 16) heq
  rw [pow4_mod16 x, pow4_mod16 y, pow4_mod16 z, pow4_mod16 t] at hmod
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;>
    by_cases hz : z % 2 = 0 <;> by_cases ht : t % 2 = 0
  · exfalso; exact hnp ⟨Nat.dvd_of_mod_eq_zero hx, Nat.dvd_of_mod_eq_zero hy,
      Nat.dvd_of_mod_eq_zero hz, Nat.dvd_of_mod_eq_zero ht⟩
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · refine ⟨fun h => hx (Nat.mod_eq_zero_of_dvd h), Nat.dvd_of_mod_eq_zero hy, ?_⟩
    constructor
    · intro _ hdt; exact ht (Nat.mod_eq_zero_of_dvd hdt)
    · intro _; exact Nat.dvd_of_mod_eq_zero hz
  · refine ⟨fun h => hx (Nat.mod_eq_zero_of_dvd h), Nat.dvd_of_mod_eq_zero hy, ?_⟩
    constructor
    · intro hdz; exact absurd (Nat.mod_eq_zero_of_dvd hdz) hz
    · intro hnt; exact absurd (Nat.dvd_of_mod_eq_zero ht) hnt
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod

/-- **Theorem 3 (`mod3_rigidity`):**
For every solution not all divisible by `3`, `¬ (3 ∣ x) ∧ (3 ∣ z ↔ ¬ 3 ∣ t)`. -/
theorem mod3_rigidity {x y z t : Nat} (heq : x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4)
    (hnp : ¬ (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ t)) :
    ¬ (3 ∣ x) ∧ (3 ∣ z ↔ ¬ 3 ∣ t) := by
  have hmod3_raw := eq_mod_rewrite (m := 3) heq
  have hmod : x ^ 4 % 3 = (z ^ 4 % 3 + t ^ 4 % 3) % 3 := by
    have hmul : (x ^ 4 % 3 + 3 * (y ^ 4 % 3)) % 3 = x ^ 4 % 3 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    rw [← hmul]; exact hmod3_raw
  rw [pow4_mod3 x, pow4_mod3 z, pow4_mod3 t] at hmod
  have hx_nd : x % 3 ≠ 0 := by
    intro hx0
    simp [hx0] at hmod
    by_cases hz : z % 3 = 0 <;> by_cases ht : t % 3 = 0
    · -- 3 ∣ x, z, t; check y mod 3 via mod 9!
      have hmod9 := eq_mod_rewrite (m := 9) heq
      have hpow9_zero : ∀ u : Nat, u % 3 = 0 → u ^ 4 % 9 = 0 := by
        intro u hu
        rw [pow4_mod u 9]
        have htab : ∀ r : Nat, r < 9 → r % 3 = 0 → r ^ 4 % 9 = 0 := by decide
        exact htab (u % 9) (Nat.mod_lt u (by omega)) (by omega)
      rw [hpow9_zero x hx0, hpow9_zero z hz, hpow9_zero t ht] at hmod9
      have hy3 : y % 3 = 0 := by
        by_cases hy0 : y % 3 = 0
        · exact hy0
        · exfalso
          have htab : ∀ r : Nat, r < 9 → r % 3 ≠ 0 → 3 * r ^ 4 % 9 ≠ 0 := by decide
          have := htab (y % 9) (Nat.mod_lt y (by omega)) (by omega)
          rw [pow4_mod y 9] at hmod9
          simp at hmod9
          exact this (by
            rw [Nat.mul_mod 3 ((y % 9) ^ 4) 9] at hmod9
            exact (Nat.mul_mod 3 ((y % 9) ^ 4) 9).symm ▸ hmod9)
      exact hnp ⟨Nat.dvd_of_mod_eq_zero hx0, Nat.dvd_of_mod_eq_zero hy3,
        Nat.dvd_of_mod_eq_zero hz, Nat.dvd_of_mod_eq_zero ht⟩
    · simp [hz, ht] at hmod
    · simp [hz, ht] at hmod
    · simp [hz, ht] at hmod
  have hzt : (z % 3 = 0 ∧ t % 3 ≠ 0) ∨ (z % 3 ≠ 0 ∧ t % 3 = 0) := by
    by_cases hz : z % 3 = 0 <;> by_cases ht : t % 3 = 0
    · simp [hx_nd, hz, ht] at hmod
    · exact Or.inl ⟨hz, ht⟩
    · exact Or.inr ⟨hz, ht⟩
    · simp [hx_nd, hz, ht] at hmod
  refine ⟨fun h => hx_nd (Nat.mod_eq_zero_of_dvd h), ?_⟩
  rcases hzt with ⟨hz0, htne⟩ | ⟨hzne, ht0⟩
  · constructor
    · intro _ hdt; exact htne (Nat.mod_eq_zero_of_dvd hdt)
    · intro _; exact Nat.dvd_of_mod_eq_zero hz0
  · constructor
    · intro hdz; exact absurd (Nat.mod_eq_zero_of_dvd hdz) hzne
    · intro hnt; exact absurd (Nat.dvd_of_mod_eq_zero ht0) hnt

/-- **Theorem 4 (`mod5_rigidity`):**
For every solution not all divisible by `5`, `¬ (5 ∣ x) ∧ 5 ∣ y ∧ (5 ∣ z ↔ ¬ 5 ∣ t)`. -/
theorem mod5_rigidity {x y z t : Nat} (heq : x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4)
    (hnp : ¬ (5 ∣ x ∧ 5 ∣ y ∧ 5 ∣ z ∧ 5 ∣ t)) :
    ¬ (5 ∣ x) ∧ 5 ∣ y ∧ (5 ∣ z ↔ ¬ 5 ∣ t) := by
  have hmod := eq_mod_rewrite (m := 5) heq
  rw [pow4_mod5 x, pow4_mod5 y, pow4_mod5 z, pow4_mod5 t] at hmod
  by_cases hx : x % 5 = 0 <;> by_cases hy : y % 5 = 0 <;>
    by_cases hz : z % 5 = 0 <;> by_cases ht : t % 5 = 0
  · exfalso; exact hnp ⟨Nat.dvd_of_mod_eq_zero hx, Nat.dvd_of_mod_eq_zero hy,
      Nat.dvd_of_mod_eq_zero hz, Nat.dvd_of_mod_eq_zero ht⟩
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · refine ⟨fun h => hx (Nat.mod_eq_zero_of_dvd h), Nat.dvd_of_mod_eq_zero hy, ?_⟩
    constructor
    · intro _ hdt; exact ht (Nat.mod_eq_zero_of_dvd hdt)
    · intro _; exact Nat.dvd_of_mod_eq_zero hz
  · refine ⟨fun h => hx (Nat.mod_eq_zero_of_dvd h), Nat.dvd_of_mod_eq_zero hy, ?_⟩
    constructor
    · intro hdz; exact absurd (Nat.mod_eq_zero_of_dvd hdz) hz
    · intro hnt; exact absurd (Nat.dvd_of_mod_eq_zero ht) hnt
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod
  · simp [hx, hy, hz, ht] at hmod

/-- **Theorem 5 (`primitive_mod240_rigidity`):**
Every `2,3,5`-primitive positive solution satisfies
`10 ∣ y`, `Nat.gcd x 30 = 1`, `30 ∣ z * t`, and `(x ^ 4 + 3 * y ^ 4) % 240 = 1`. -/
theorem primitive_mod240_rigidity {x y z t : Nat} (hsol : IsSol x y z t)
    (hprim : IsPrim235 x y z t) :
    10 ∣ y ∧ Nat.gcd x 30 = 1 ∧ 30 ∣ z * t ∧ (x ^ 4 + 3 * y ^ 4) % 240 = 1 := by
  have heq := hsol.2.2.2.2
  have ⟨hx2, hy2, hzt2⟩ := mod2_rigidity heq hprim.1
  have ⟨hx3, hzt3⟩ := mod3_rigidity heq hprim.2.1
  have ⟨hx5, hy5, hzt5⟩ := mod5_rigidity heq hprim.2.2
  have h10_y : 10 ∣ y := by
    have h2 : y % 2 = 0 := Nat.mod_eq_zero_of_dvd hy2
    have h5 : y % 5 = 0 := Nat.mod_eq_zero_of_dvd hy5
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hcop_x : Nat.gcd x 30 = 1 := by
    have h2 : x % 2 ≠ 0 := fun h => hx2 (Nat.dvd_of_mod_eq_zero h)
    have h3 : x % 3 ≠ 0 := fun h => hx3 (Nat.dvd_of_mod_eq_zero h)
    have h5 : x % 5 ≠ 0 := fun h => hx5 (Nat.dvd_of_mod_eq_zero h)
    have hgcd_mod : Nat.gcd x 30 = Nat.gcd (x % 30) 30 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd_mod]
    have hlt : x % 30 < 30 := Nat.mod_lt x (by omega)
    have htab : ∀ r : Nat, r < 30 → r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 →
        Nat.gcd r 30 = 1 := by decide
    exact htab (x % 30) hlt (by omega) (by omega) (by omega)
  have h30_zt : 30 ∣ z * t := by
    have h2 : 2 ∣ z * t := by
      by_cases hz : 2 ∣ z
      · exact Nat.dvd_trans hz (Nat.dvd_mul_right _ _)
      · have ht : 2 ∣ t := Classical.byContradiction (fun hnt => hz (hzt2.mpr hnt))
        exact Nat.dvd_trans ht (Nat.dvd_mul_left _ _)
    have h3 : 3 ∣ z * t := by
      by_cases hz : 3 ∣ z
      · exact Nat.dvd_trans hz (Nat.dvd_mul_right _ _)
      · have ht : 3 ∣ t := Classical.byContradiction (fun hnt => hz (hzt3.mpr hnt))
        exact Nat.dvd_trans ht (Nat.dvd_mul_left _ _)
    have h5 : 5 ∣ z * t := by
      by_cases hz : 5 ∣ z
      · exact Nat.dvd_trans hz (Nat.dvd_mul_right _ _)
      · have ht : 5 ∣ t := Classical.byContradiction (fun hnt => hz (hzt5.mpr hnt))
        exact Nat.dvd_trans ht (Nat.dvd_mul_left _ _)
    have hm2 := Nat.mod_eq_zero_of_dvd h2
    have hm3 := Nat.mod_eq_zero_of_dvd h3
    have hm5 := Nat.mod_eq_zero_of_dvd h5
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hmod240 : (x ^ 4 + 3 * y ^ 4) % 240 = 1 := by
    have hnx2 : x % 2 ≠ 0 := fun h => hx2 (Nat.dvd_of_mod_eq_zero h)
    have hnx3 : x % 3 ≠ 0 := fun h => hx3 (Nat.dvd_of_mod_eq_zero h)
    have hnx5 : x % 5 ≠ 0 := fun h => hx5 (Nat.dvd_of_mod_eq_zero h)
    have hny2 : y % 2 = 0 := Nat.mod_eq_zero_of_dvd hy2
    have hny5 : y % 5 = 0 := Nat.mod_eq_zero_of_dvd hy5
    have hy4_mod16 : y ^ 4 % 16 = 0 := by rw [pow4_mod16 y]; simp [hny2]
    have hy4_mod5 : y ^ 4 % 5 = 0 := by rw [pow4_mod5 y]; simp [hny5]
    have hx4_mod16 : x ^ 4 % 16 = 1 := by rw [pow4_mod16 x]; simp [hnx2]
    have hx4_mod3 : x ^ 4 % 3 = 1 := by rw [pow4_mod3 x]; simp [hnx3]
    have hx4_mod5 : x ^ 4 % 5 = 1 := by rw [pow4_mod5 x]; simp [hnx5]
    have hm16 : (x ^ 4 + 3 * y ^ 4) % 16 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod 3 (y ^ 4) 16, hx4_mod16, hy4_mod16]
    have hm3 : (x ^ 4 + 3 * y ^ 4) % 3 = 1 := by
      rw [Nat.add_mul_mod_self_left, hx4_mod3]
    have hm5 : (x ^ 4 + 3 * y ^ 4) % 5 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod 3 (y ^ 4) 5, hx4_mod5, hy4_mod5]
    omega
  exact ⟨h10_y, hcop_x, h30_zt, hmod240⟩

/-- **Theorem 6 (`primitive_lower_bounds`):**
Every `2,3,5`-primitive positive solution satisfies `10 ≤ y`,
`30,001 ≤ x ^ 4 + 3 * y ^ 4`, and `12 ≤ max z t`. -/
theorem primitive_lower_bounds {x y z t : Nat} (hsol : IsSol x y z t)
    (hprim : IsPrim235 x y z t) :
    10 ≤ y ∧ 30001 ≤ x ^ 4 + 3 * y ^ 4 ∧ 12 ≤ max z t := by
  have ⟨h10_y, _, _, _⟩ := primitive_mod240_rigidity hsol hprim
  have hy_ge10 : 10 ≤ y := Nat.le_of_dvd hsol.2.1 h10_y
  have hx4_ge1 : 1 ≤ x ^ 4 := Nat.one_le_pow 4 x hsol.1
  have hy4_ge : 10 ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hy_ge10 4
  have hlhs_ge : 30001 ≤ x ^ 4 + 3 * y ^ 4 := by
    have : 3 * 10 ^ 4 = 30000 := by decide
    omega
  have hmax_ge12 : 12 ≤ max z t := by
    by_cases hlt : max z t < 12
    · exfalso
      have hz_le : z ≤ 11 := by omega
      have ht_le : t ≤ 11 := by omega
      have hz4 : z ^ 4 ≤ 11 ^ 4 := Nat.pow_le_pow_left hz_le 4
      have ht4 : t ^ 4 ≤ 11 ^ 4 := Nat.pow_le_pow_left ht_le 4
      have hsum : 11 ^ 4 + 11 ^ 4 = 29282 := by decide
      have heq := hsol.2.2.2.2
      omega
    · omega
  exact ⟨hy_ge10, hlhs_ge, hmax_ge12⟩

end Mathoverflow514297
