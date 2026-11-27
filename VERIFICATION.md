# Local Lean verification

Lean 4.35.0-rc3 compiled the Mathlib-only Challenge independently from the Solution. The Solution was checked against a local build of the pinned dependencies and proof modules. The 91 packaged dependency sources were compared byte for byte against that build's source tree.

All six declarations in the Comparator configuration were checked with `#print axioms`. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The version 0.4 metadata also passed schema validation.

The GitHub Actions run uses Palomar's full mechanical preflight at the workflow revision pinned in `.github/workflows/palomar-preflight.yml`.
