# Infinite Finitely Presented Nilsemigroups of Index Two and of Unbounded Index (Lean 4)

**Preprint (Zenodo):** https://doi.org/10.5281/zenodo.25325073  
**Summary page:** https://aliuyar.dev/math/shevrin-finitely-presented-nilsemigroups/

## Main results

We answer L. N. Shevrin's Questions 2 and 3 (Ivanov-Pogodaev & Kanel-Belov, *Algebra and Logic* **63** (2025), arXiv:2206.11031 p. 22; Ivanov-Pogodaev, *Funct. Anal. Appl.* 2023, Questions 5.3 & 5.4):

1. **Sharp minimal nil index 2 (YES):** There exists an infinite ordinarily finitely presented semigroup in which every square equals zero ($x^2 = 0$).
2. **Unbounded nil index (NO):** There exists an infinite ordinarily finitely presented nilsemigroup in which every element has a vanishing positive power, yet no single finite exponent works for all elements.

*Priority note:* A 2021 Math-Net.Ru seminar abstract (33714) mentions exponent two while citing a paper proving exponent nine, and later publications still list minimal index and unbounded index as open goals. That announcement is explicitly noted in Section 1 and `SOURCES.md`; no priority claim over it is made.

## Formal verification

- **Toolchain:** Pure Lean `4.35.0` (`lean/lean-toolchain`), **zero external dependencies** (no Mathlib), 43 files, 6,337 lines.
- **Public statements:** [lean/Interface.lean](lean/Interface.lean) and [lean/Proof.lean](lean/Proof.lean) (0 project constants in all four exported statements; includes full universal properties).
- **Axioms & replays:** `propext`, `Classical.choice`, `Quot.sound` only; 0 forbidden tokens; accepted by 6 proof checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) plus `leanchecker --fresh Proof`.
- Reproduce from scratch: `./verify.sh`.

## AI assistance & status

AI coding agents operated by Ali Uyar assisted with the constructions, Lean formalization, testing, and exposition. Independent human peer review is pending.
