> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# MathOverflow 514297 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12823` (MathOverflow 514297: `x^4 + 3*y^4 = z^4 + t^4` in positive integers).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `MO514297.lean` (`388` lines, `19,208` bytes, SHA256 `01285f38c2f4415614b3bc9d04fe0c6cee6fb38d92ad4ba0a720b040d800b36d`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `Mathoverflow514297.exists_primitive_of_sol`: Minimal-sum descent proving that any positive solution yields a `2,3,5`-primitive positive solution (`IsPrim235`).
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `Mathoverflow514297.mod2_rigidity`: For every solution not all even, `¬ (2 ∣ x) ∧ 2 ∣ y ∧ (2 ∣ z ↔ ¬ 2 ∣ t)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `Mathoverflow514297.mod3_rigidity`: For every solution not all divisible by `3`, `¬ (3 ∣ x) ∧ (3 ∣ z ↔ ¬ 3 ∣ t)`. (Note `3 ∣ y` is not forced mod `9`, since `2^4 + 3 * 1^4 = 19 ≡ 1 (mod 9)`.)
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `Mathoverflow514297.mod5_rigidity`: For every solution not all divisible by `5`, `¬ (5 ∣ x) ∧ 5 ∣ y ∧ (5 ∣ z ↔ ¬ 5 ∣ t)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `Mathoverflow514297.primitive_mod240_rigidity`: Every `2,3,5`-primitive positive solution satisfies `10 ∣ y`, `Nat.gcd x 30 = 1`, `30 ∣ z * t`, and `(x^4 + 3 * y^4) % 240 = 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
6. `Mathoverflow514297.primitive_lower_bounds`: Every `2,3,5`-primitive positive solution satisfies `10 <= y`, `30001 <= x^4 + 3 * y^4`, and `12 <= max z t`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.

## Docstring Note

The `.lean` file is kept byte-for-byte identical to the audited build. The title comment at lines 5-6 retains stale text (`30 | y`, `y >= 30`, `x^4 + 3*y^4 >= 2,430,001`); the proved theorems (`primitive_mod240_rigidity`, `primitive_lower_bounds`) and lines 23-32 accurately state `10 | y`, `y >= 10`, `x^4 + 3*y^4 >= 30,001`, and `max z t >= 12` (since `3 | y` is not forced mod `9`).

## Honest Scope

This formalization proves minimal-solution descent, exact mod-16 / mod-3 / mod-5 / mod-240 rigidity (`10 ∣ y`, `gcd(x, 30) = 1`, `30 ∣ z * t`, `x^4 + 3*y^4 ≡ 1 (mod 240)`), and unconditional lower bounds (`10 <= y`, `30001 <= x^4 + 3*y^4`, `12 <= max z t`). Whether any positive integer solution exists remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO514297.lean
shasum -a 256 -c SHA256SUMS.txt
```
