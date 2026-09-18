# C540: Actual cut integration carriers and ordinary variable volumes

Base: verified and pushed C539 `bb1049d128a09916b86db13b06b488e750ec9e5f`.
Four additive modules,639 source lines,33 public declarations
(nine definitions,24 theorems),nine excluded private helpers.
All3625 preceding production sources are unchanged.

## Source and precise interpretation

Locked arXiv:2408.07818v3 SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Printed68--73 were reread completely in C540. Definition8.3(1) cuts a
C-only molecule,assigns ALL empty ends to the free output,and replaces a
crossing bond by one free copy and one fixed copy. Definition8.12(2) maps
the original integrated bond to that free copy and reads the fixed copy
from the SAME free phase. The first paragraph of Proposition8.14 and
equations(8.3)--(8.4) require the exact E-star/atom partition and epsilon
normalization before contact-factor and operator composition.

These proofs use the existing actual toyCutIncidence and standalone
toyCutOutput constructions,including their genuine relining and native
component-restriction naming. Some algebraic lemmas need only the source
line-path certificate and may evaluate that construction for a molecule
with O-atoms. This is NOT an equivalence to the general O-segment surgery
of Definition8.3(2) or the different assignment in Definition8.12(3).
The paper interpretation of the delivered cut bridge is the C-only case.

## Proved dependency removal

Each integrated whole-cut copy projects to its genuine original E-star
edge. A crossed bond's integrated copy must be the FREE copy;the FIXED
copy is excluded. An uncut edge has only one actual copy;this follows from
port arity and actual side membership,not an assumed bijection.
Surjectivity separately handles crossing bonds,uncut bonds,nonempty free
ends and empty ends. Inherited fixed ends never enter E-star.

The resulting actual equivalence preserves original-edge identity
pointwise. Its finite coordinate reindexing preserves ordinary phase
Lebesgue volume. The fixed cut block is CONSTRUCTED by reading the SAME
original glued phase. It depends on original integrated variables for
new fixed ends;it is not treated as a separate independent parameter.
Exact gluing recovers every original all-edge reading,and the actual
toyCutAssociatedVariables reader retains every signed real atom clock.

Each standalone output's E-star is matched to the actual whole-cut E-star
on that side,using the existing output-edge equivalence. Their DISJOINT
SUM is then equivalent to the original E-star carrier,with pointwise
original decoders on both branches. The atom sum similarly preserves
the original side-selected atom identity. Cardinalities are derived
FROM these equivalences,never used to invent a coordinate correspondence.

The original integer exponent adds across the actual free output and
fixed remainder. Whole-cut normalization is unchanged for any real
epsilon. Product factorization explicitly requires nonzero epsilon,
because arbitrary integer powers cannot be split at zero across opposite
signs;the paper's positive diameter satisfies this condition.

Finally,the actual star-phase partition and signed-clock partition
combine into a genuine measurable equivalence from ORIGINAL real
associated variables to the pair of ACTUAL output integration carriers.
Its ordinary dz_Estar dt pushforward is EXACTLY the product of the two
original output Lebesgue measures. Four pointwise readers expose the
same original phases and atom times. Empty selections,empty carriers,
inherited fixed ends and arbitrary natural dimensions are retained.
No fullness assumption is introduced.

## Frozen declaration inventory

The [four-source manifest](CUT_INTEGRATION_CARRIERS_C540_SHA256.txt)
freezes all33 public declarations,registered exactly once in both registries.
Nine private carrier/regroup helpers are excluded.

- `Boltzmann.Molecule.RawIncidence.toyCutStarEdge_original_mem`
- `Boltzmann.Molecule.RawIncidence.toyCutStarEdge_side_of_crosses`
- `Boltzmann.Molecule.RawIncidence.toyCutStarEdgeEquiv`
- `Boltzmann.Molecule.RawIncidence.toyCutStarEdgeEquiv_original`
- `Boltzmann.Molecule.RawIncidence.toyCutStarPhaseMeasurableEquiv`
- `Boltzmann.Molecule.RawIncidence.toyCutStarPhaseMeasurableEquiv_apply`
- `Boltzmann.Molecule.RawIncidence.measurePreserving_toyCutStarPhaseMeasurableEquiv`
- `Boltzmann.Molecule.RawIncidence.toyCutFixedPhaseReader`
- `Boltzmann.Molecule.RawIncidence.measurable_toyCutFixedPhaseReader`
- `Boltzmann.Molecule.RawIncidence.toyCut_glueFixedPhase`
- `Boltzmann.Molecule.RawIncidence.toyCutAssociatedVariables_glueFixedPhase`
- `Boltzmann.Molecule.RawIncidence.toyCut_starEdges_card`
- `Boltzmann.Molecule.RawIncidence.toyCut_associatedEpsilonExponent`
- `Boltzmann.Molecule.RawIncidence.toyCut_associatedEpsilonFactor`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputStarEdgeEquiv`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputStarSumEquiv`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputStarSumEquiv_inl`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputStarSumEquiv_inr`
- `Boltzmann.Molecule.MoleculeData.toyCutOutput_starEdges_card_add`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputAtomSumEquiv`
- `Boltzmann.Molecule.MoleculeData.toyCutOutput_atomCount_add`
- `Boltzmann.Molecule.MoleculeData.toyCutOutput_associatedEpsilonExponent_add`
- `Boltzmann.Molecule.MoleculeData.toyCutOutput_associatedEpsilonFactor_mul`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputPhaseMeasurableEquiv`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputTimeMeasurableEquiv`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputRealAssociatedMeasurableEquiv`
- `Boltzmann.Molecule.MoleculeData.measurePreserving_toyCutOutputPhaseMeasurableEquiv`
- `Boltzmann.Molecule.MoleculeData.measurePreserving_toyCutOutputTimeMeasurableEquiv`
- `Boltzmann.Molecule.MoleculeData.measurePreserving_toyCutOutputRealAssociatedMeasurableEquiv`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputRealAssociatedMeasurableEquiv_free_phase`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputRealAssociatedMeasurableEquiv_fixed_phase`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputRealAssociatedMeasurableEquiv_free_time`
- `Boltzmann.Molecule.MoleculeData.toyCutOutputRealAssociatedMeasurableEquiv_fixed_time`

## Verification

All four ignored prototypes ACTUALLY passed trust-zero compilation,
warnings as errors and autoImplicit false:
carrier18831(19.292s),coordinates98517(19.095s),
partition69233(18.527s),volume76236(17.516s).
Successful logs are empty. Intermediate failures were Boolean/equality
elaboration,proof-only section variables,notation projection prechecking,
and a dependent type-inference timeout. Explicit types and exact readers
resolved them;no statement weakened and no trust/linter check disabled.
Only the large product-volume proof receives an explicit heartbeat budget.

Root reviewed actual cut-copy ownership,source/target star restrictions,
dependent fixed-phase reading,original atom naming,empty-edge assignment,
integer exponent arithmetic,nonzero-diameter requirement,product regrouping
and four pointwise readers. Delegated agents remain usage-limited;
no independent agent review is claimed.
Fresh production build and all six actual-path source/umbrella/audit checks
ACTUALLY passed in session71128:build111.899s,strict batch121.746s.
Each strict command used trust=0,warningAsError=true and autoImplicit=false.
Source and umbrella logs were empty. All33 new public declarations use
only propext,Classical.choice,Quot.sound. Complete source/namespace/registry/
private-inventory/command/log-hash QA passed independently of the runner.

- Strict index tree: `562484526755e0a02e6f77f743704e8514c7f4c9`.
- Manifest SHA256: `f537bec16e22f5fe822a17e002fcfbcd2ae2330828637fbe4d795060a604f071`.
- Parent receipts: `dc36c67e2366df79db82ceed98efcd255b6f0aca431dce26da1a62f96a3ebbab`.
- Individual strict receipts: `6ceb523d003a7642865c0ce921e0b778736d7cc275de5177f2a6251cb4a14d35`.
- Compiler/environment receipt: `27c519327a334c311c90a4d16feea49b91521483280312aea5712202e05b924f`.
- Build log: `fb66853470c3e064f5e76af733f4b18d66cd8b36bd36f05e9596d15abb657317`.
- Audit log: `28ae1632190733369cf59e37cdafbabb1d6cd7c66cc676b1e1643600cbab7ba7`.

Only four receipt documents change after this strict tree. Final unchanged
full gates must pass on the intended index before a sairmath checkpoint
and authorized push;the commit message records their actual final tree,
exit and log hash. Counts:3629 imports,24484 blueprint,22331 audit.

## Remaining boundary

This is ORDINARY variable volume,not a factorization of the singular
contact distribution. The whole strict-time indicator is not replaced
by a product of separately chosen domains. New fixed values remain
dependent on the corresponding free phase. Actual fixed-end contact
operators and their ordered composition,compatibility with local Delta
factors,and the general O-segment Dirac-chain transformation remain open.
No unrestricted Delta,physical prescription acceptance,Proposition8.14,
Sections1--8 or Theorem1 closure is claimed.

Next prove a genuine actual fixed-end/contact or ordered integral bridge;
do not repackage these carrier equalities as another milestone.
All new Alexander/BFK,Section15 and external counting remain externally owned.

C539 was ACTUALLY pushed in session90274 and remote main reread matched.
Its final unchanged full13376 exit0 in125.597s on tree841b330b;
logSHA256 `c1e43d26da03b653f0b2b17b5f2b057a8913d8a9420d658c899a9ce07c6b453b`.
Protected main PARALLEL_WORK_SPLIT SHA256 remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.
