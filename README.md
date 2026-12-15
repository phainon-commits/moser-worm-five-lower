# Independent Lean replay

Builds the project on Lean 4.33.1 with the exact mathlib commit in mathlib-rev. Copy or check out this directory as a repository root. The Lean sources are under src and compile-time inputs are under data. Keep all working files in the sibling cloud-work directory.

This source tree provides the unconditional Lean declaration
`FifthStrict.GlobalStrict.fifth_worm_strict` of type `FifthStrict.mu4 < FifthStrict.mu5`.
The final source integration discharges the 200 previously pending physical boxes and their
908 recorded subbox obligations. Part 113 contributes 187 source boxes with 711 obligations;
part 768 contributes 13 with 197.

## Verified Cloud Seal

The full Ubuntu cold build and independent `leanchecker` kernel replay of all **51,748** modules has completed and written `seal.json` (`status: "sealed"`):

- **Theorem**: `FifthStrict.GlobalStrict.fifth_worm_strict : FifthStrict.mu4 < FifthStrict.mu5` (module `GlobalStrict`)
- **Toolchain**: `Lean 4.33.1` (`x86_64-unknown-linux-gnu`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) + `leanchecker --verbose GlobalStrict`
- **Base & shard build run**: [Actions Run #23 (`49235954150`)](https://github.com/phainon-commits/moser-worm-five-lower/actions/runs/49235954150) (`base-1/2/3` + `96/96` leaf shards)
- **Final join & kernel seal run**: [Actions Run #25 (`49518656365`)](https://github.com/phainon-commits/moser-worm-five-lower/actions/runs/49518656365) at commit `b1f68d71e6b9f457ac0c225285831a26c8624c91`
- **Axiom dependencies**: 3 standard Lean axioms (`Classical.choice`, `Quot.sound`, `propext`) + 36,206 recognized `native_decide` compiler-trust axioms (0 `sorryAx`, 0 custom axioms)
- **Checked-in receipts** (`verification/run-49518656365/`):
  - [`seal.json`](verification/run-49518656365/seal.json)
  - [`audit-receipt.json`](verification/run-49518656365/audit-receipt.json)
  - [`provenance.txt`](verification/run-49518656365/provenance.txt)
  - [`verification-receipts.zip`](verification/run-49518656365/verification-receipts.zip) (untouched Actions artifact archive containing the above plus `final-contract.log`, `final-global-kernel.log`, and `final-kernel.log`; raw `.log` files remain inside the archive to satisfy `check_tree.py`)

The repository includes its frozen build-manifest.json. Validate the checked-in sources before starting any compilation.

    python -B check_tree.py
    python -B replay.py plan

In an environment created by the pinned Lake project, the three stage commands are

    python -B replay.py --stage base
    python -B replay.py --stage leaves --shard 0/20 --jobs 1
    python -B replay.py --stage final

Run leaves for every zero-based index from 0 to N−1, with N equal to the manifest's shard count. For local serial testing, default artifacts from each command become inputs for subsequent stages. For a separate runner, --incoming expects a directory containing proof-base and proof-lane-NN directories. --work overrides the otherwise fresh stage directory. A repeated stage requires a new empty work location. For Ubuntu, bootstrap.sh installs the pinned toolchain, resolves external modules through Lake, then runs the same public stage command. Use ./bootstrap.sh via bash.

A manifest fixes the project source set, each source hash, exact byte size, import list, topological depth, artifact owner and every data file. Replayed owners are disjoint. Each built module is elaborated by Lean and loaded by the toolchain's leanchecker. Artifacts carry checksums and each compressed upload is refused at 500,000,000 bytes. Each owner uploads its receipt and bounded ZIP volumes as separate Actions artifacts. Restore downloads one compressed volume at a time, extracts it, and deletes the compressed copy. Restore also checks the unpacked byte budget and available disk space. --max-download-bytes adjusts the latter configured ceiling.

Final requires the theorem named FifthStrict.GlobalStrict.fifth_worm_strict in GlobalStrict, with exact usable type FifthStrict.mu4 < FifthStrict.mu5 and no extra proof arguments. It separately runs leanchecker --verbose GlobalStrict, prints the theorem's axiom dependencies, and checks an alias of that exact type. Recognized compiler trust for native_decide is reported separately. A missing theorem, conditional theorem or unsupported axiom leaves no seal.json and exits nonzero. Prior successful conditional or structural auditing may still be recorded in audit-receipt.json.

The Actions workflow uses 20 concurrent slots on Ubuntu public repository runner capacity and dispatches manually. Launching it requires the intended source and manifest. Standard private runners may fail the capacity check. A trial with test_replay.py verifies real Lean on a small graph and exercises release-blocking negative cases.

The final runner still needs space for all restored object files, mathlib, and its own outputs. The default expanded transfer cap is 6 GiB; the workflow input max_object_bytes adjusts it without overriding actual free-space checks. Rerun all jobs together so the artifact attempt identifiers agree.
