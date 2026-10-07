# Reproducing the Lean checks

This package contains selected source files and exact dependency pins, not a bundled toolchain or compiled dependency cache. You need Git, Node.js 20.11 or newer, and Lean/Lake 4.34.1. Install Lean through the official release or elan using your preferred local installation method; this repository does not install software or alter global configuration.

The instructions below are prepared for a clean checkout. A new clean-checkout compilation was not performed during publication packaging. The existing recorded checks used the same 44 source bytes and exact compiler/dependency pins.

## Check the source bytes

From the repository root:

```sh
node scripts/verify-sources.mjs
node scripts/check-lean.mjs --list
```

The first command checks all 44 audited Lean sources against SHA-256 and byte counts. It also checks the 35 unchanged upstream files against their original Git blob IDs. These checks verify source identity, not mathematical correctness. The second prints the planned serial compilation order without running Lean.

## Obtain pinned dependencies

The included `formalization/lean-toolchain` selects `leanprover/lean4:v4.34.1`. `formalization/lake-manifest.json` pins mathlib and all eight transitive source packages. Do not regenerate that manifest with `lake update` if you intend to reproduce this version.

From `formalization/`, fetch the official dependency cache explicitly. The automatic downstream cache hook should be disabled during dependency setup.

PowerShell:

```powershell
$env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
lake exe cache get --cache-from=master,legacy Mathlib
```

POSIX shell:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get --cache-from=master,legacy Mathlib
```

These commands obtain missing dependency sources using the existing manifest and official mathlib cache artifacts. The large closure is necessary because the unchanged upstream model imports `Mathlib`. The earlier accepted checks used 8,908 official cache files. No fork or unsafe cache is requested. Cache availability can change; if unavailable, rebuilding pinned dependency sources is an alternative, and the failure must not be treated as a verified proof run.

Check the active compiler:

```sh
lake env lean --version
```

It must report Lean 4.34.1. Then return to the repository root.

## Check the proofs and inspect their meaning

```sh
node scripts/check-lean.mjs
```

The script calls `lake env lean` serially with `autoImplicit=false`, writes only ignored local build outputs, and stops on any failed source. It verifies source hashes before compilation, uses the exact selected build order, and saves its fresh output in ignored `local-check/`. It does not replace the historical audit or manufacture Lake trace metadata. Using serial checks also avoids a Windows issue seen when many large mathlib imports were checked concurrently.

The final `Kiselev.lean` prints 29 axiom reports, and `ClaimInspection.lean` prints the main theorem types and geometric definitions. Inspect those statements and reports as well as the exit codes. The permitted standard assumptions are `propext`, `Classical.choice`, and `Quot.sound`. A failed elaboration or a diagnostic declaration containing `sorryAx` is not an accepted proof. The script rejects diagnostic `sorryAx`, `Lean.ofReduceBool`, and sorry warnings, and checks the 29 final root axiom reports against that allowlist.

The earlier local evidence is summarized in [evidence/proof-audit.json](evidence/proof-audit.json). [evidence/theorem-statements-utf8.txt](evidence/theorem-statements-utf8.txt) provides the previously printed theorem types and independent geometric definitions in readable UTF-8. [evidence/ENCODING.md](evidence/ENCODING.md) explains the exact reversible recovery from the historical console encoding. Compiler acceptance proves the displayed formal statements relative to the imported environment; it does not establish that they are new.
