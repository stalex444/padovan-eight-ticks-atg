# Reproducing the checks

The Lean toolchain is `leanprover/lean4:v4.35.0-rc2`. Mathlib is pinned at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The manifest pins the transitive packages. Run these commands from the top of a clean checkout.

```sh
lake exe cache get
lake build
lake env leanchecker Solution
python3 examples/thresholds.py
```

The build includes `Axioms.lean`. Each of the four solution statements depends on `propext`, `Classical.choice` and `Quot.sound`. The only four expected warnings are the four intentional placeholders in the independently compiled `Challenge.lean`. The solution imports Mathlib alone.

- [Build log](build.txt) and [axiom report](axioms.txt) from a clean build of the project using a local cache of the pinned dependencies.
- [Local comparison](comparison.txt) of prepared exports of the Challenge and Solution targets on macOS. The comparison used the primitive targets from the pinned Lake toolchain, quotient primitives, the four requested theorems and permitted axioms. The Lean paranoid, lean4lean, nanoda, con-leche, con-ron and default Lean kernels accepted the solution export. The warning in the log records that the local run had no Linux sandbox. These logs are evidence of local checks only.
- [Additional local checks](preflight.txt) cover metadata, declarations, source identity and example consistency.
- [Example output](../examples/thresholds.txt) uses exact rational bounds for the real root. The script certifies only the displayed examples. The Lean proof covers the infinite language.

For a fresh independent comparison use the repository's **Palomar mechanical preflight** workflow. It invokes the pinned PalomarSubmission pipeline in full mode on the selected revision. Its result appears in GitHub Actions. Editorial review and registration are separate.

The paper can be rebuilt with Tectonic from `paper/Padovan_Eight_Ticks_ATG.tex`. To check the distributed files locally, run `shasum -a 256 -c SHA256SUMS` in the project root.
