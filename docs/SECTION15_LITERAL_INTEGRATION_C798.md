# C798: actual Section 15 literal-input cutting integration

This is a file-scoped integration of the verified delivery
`ce0e0c44610dd5cfe160076d83cc51a9b835a4a0` (parent
`c8a360cf0e731d94d38924c84da6a63a22e5081c`), whose immutable worker source is
`a7fec1c599bccfd363d7d0dbca039d95ecfaf6c6`, onto C796
`a6d182d6b1c88c7342bed8dab2d252ece90d6354`. It does not merge old worker
ancestry or include the later worker tail. Combined build and umbrella/audit strict checks
passed; final stable-index full verification/push are pending at this snapshot.

## Actual paper step, producer and call

| Paper step | Actual producer | Application and removed internal input |
|---|---|---|
| Proposition 15.10 Option 2, (15.8)-(15.9), final weighted comparison | `MoleculeData.section15CombinedCell_selective_up_native_gain` and `section15CombinedCell_selective_dn_native_gain` | Construct one native inventory and cutting tree, full Good/Normal/Bad classification, and the original upsilon/2 weighted gain. The final selected-growth consumer uses these producers; the gain is not supplied as an oracle. |
| Proposition 15.1 on a genuine finite regular history component | `HardSphere.Section15.section15WordComponent_native_gain` | Derives full/all-C/NoTwo/connected qualification from the original history, constructs the growth cases and supplies the connection alternative from the original upper/lower closure bounds. |
| Literal (7.8) input and finite cell splitting | `HardSphere.Section15.section15WordComponent_literal_input_cutting` | Proves the literal input measurable and ordered, then supplies every cell's actual gain to `section15NativeInputCutting_of_cell_gains`. The same original labels, star carrier, link factor, printed shift and real-time zero extension are retained. |

Sources: [literal consumer](../Boltzmann/Molecule/Cutting/Section15WordLiteralPartition.lean),
[actual history producer](../Boltzmann/Molecule/Cutting/Section15WordNativeSource.lean),
[up gain](../Boltzmann/Molecule/Cutting/Section15MaintrSelectiveUpGain.lean),
[down gain](../Boltzmann/Molecule/Cutting/Section15MaintrSelectiveDnGain.lean).

Retained original inputs include the finite E certificate, regular trajectory,
query/layer bound, absence of terminal collision, Gamma/rank window, approximate
fA and admissible initial links. The accepted subsystem BFK certificate remains
explicit. The Option 2 local producers retain full/all-C/NoTwo/connected support,
d >= 2, K >= 1 and the displayed connection/seed/mark/rank bounds; the history
producer supplies its applicable structural hypotheses internally.

This is not unrestricted nonfull P15.1, physical bad-mass P6.3, or a complete
P8.18 operator application. Those remain internal obligations. Only agreed
Alexander/BFK certificates are external. Theorem 1 is not declared closed.
The ROOT Section 8 next-component native pairing remains the parallel necessary
route into P6.2; no generic Delta theory or every-fixed classical kernel is added.

## Exact integration and reusable verification

The [source freeze](SECTION15_LITERAL_INTEGRATION_C798_SHA256.txt) contains
285 added Lean modules, exactly the verified worker bytes, with 1,181 public
declarations registered once in each registry and 102 private helpers omitted.
No existing Lean source is replaced. The two newer MAIN modules PieceShape and
ODeletionAutomaticNormalization remain unchanged. The combined registry counts
are 5,555 umbrella imports, 35,057 blueprint entries and 32,905 audit entries.

The delivering owner completed all 285 actual-path strict checks with
`--trust=0 -DwarningAsError=true -DautoImplicit=false`; every entry is exit 0,
executed, and tied to its exact source SHA. Receipt SHA256:
`16933342ee2f751c4dfc5847e7bbbeb0244214f2adeac3c8e38403fe0455ff1d`.
The unchanged full ten-stage verify script on that delivery exited 0; log SHA:
`2a4e683d5f01044970e013ac51eeb37d0073e7c3bf55672cfba7d6d01356abac`.
Its umbrella strict check exited 0 in 25.05 seconds. These are reused checks,
not claimed as a fresh run on the combined tree. The source dependency closure
is unchanged: 285 additions and 621 byte-identical current-MAIN dependencies.

ROOT independently checked the actual endpoint and both weighted-gain proofs.
The bounded independent integration audit checked every source/import/name and
strict-receipt entry; it is not misrepresented as a second semantic full read of
all 285 modules. Its report SHA is
`7ae161ee4e59e06ba40e16ae76edc9410d6f24691edcffbddc15c77a690451ab`.
The exact-source manifest SHA is
`3c2a0545cf0191db563f895dac443af15391cc4fa51539ce13ffc78c07c4b219`.

Two original worker files retain disclosed EOF blank lines; default diff-check
flags those two only. No failed Lean check is hidden, and no verified source is
edited just for whitespace. Combined umbrella/audit strict checks and unchanged
stable-index full verification are required before the MAIN checkpoint/push.
All four MAIN reviewer changes and all worker branches/worktrees are preserved.

## Completed current-MAIN combined receipt

ROOT session56942 REAPED actual exit 0: lake build48.767s (14,211 jobs),
strict umbrella18.943s and strict global audit51.706s. All 32,905 audited
names use only propext, Classical.choice and Quot.sound. ROOT receipt QA
session57934 exited 0 after checking every reused source receipt, current
source byte, registry suffix, actual flags and combined log digest.
Checked source index: `f7545295839267346b1f8ff3d75d27ce0e034de6`.
Build log: `8139b2f5734b56bd9b1fbd55c26493469d1d4e2f46d85b4b993c60fae11fc65a`.
Audit log: `0e30cabde2ba59d29ae2dbe45bfe3cf79689311d4a5437540f4b7fd568233a25`.
The independently checked additive-source report SHA is
`0f63a85a83df71d2e93e0c6085500a67ee013bd150f312be9101991ad76ad46e`.
Only these evidence documents change after that source gate. Final unchanged
verification and the exact MAIN/remote readback are recorded in the checkpoint
receipt; they are not claimed prematurely by this pre-final snapshot.
