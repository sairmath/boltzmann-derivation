# Chapter 5: original section changes preserve the genuine glued output

The complete [original recursive source equivalence](CHAPTER5_ORIGINAL_SOURCE_CHOICE_EQUIV_PROGRESS.md)
now preserves its ACTUAL glued value in the original exact-F root fiber.
The proof derives every adjacent interface square from the same molecule
maps and actual boundary correspondences used by that equivalence. It does
not infer output equality from a carrier or weight bijection.

[Equation587OriginalRecursiveRealization](../Boltzmann/HardSphere/Equation587OriginalRecursiveRealization.lean)
exposes its existing `rootsAt`, `rootsAt_terminal` and `pieceAt` readers.
Their definitions and every original source/sequence/forest/glued/weight
construction are unchanged. This lets the new proofs read the same actual
boundary and piece at each layer rather than select a replacement sequence.

[Equation587OriginalTreePieceTransport](../Boltzmann/HardSphere/Equation587OriginalTreePieceTransport.lean)
constructs `boundaryPermutation` from the same recursive incoming-root
bijections. Its action on the boundary is the actual prescribed label map;
no assertion about unrelated labels or preservation of an ambient [1,N]
is made. `pieceTransport` reads the original `choiceDataIso` at every node,
preserving all physical molecule data, including fixed/free ends and
initial links. Both its current-root and selected incoming-label laws
are proved. Incoming labels retain the complete original selected domain.

[Section5TerminalAnchoredCoherentIso](../Boltzmann/HardSphere/Section5TerminalAnchoredCoherentIso.lean)
proves that terminal anchoring itself is coherent, by the identity on
actual piece data and the existing theorem that it keeps the actual
adjacent interface participants. Every terminal physical label is retained.
Composing genuine coherent maps and the existing complete native candidate
isomorphism gives an actual `LabeledMoleculeIso` between the anchored
inherited-label candidates used by the original source realization.
No original inherited-label kernel or consumed-free premise is required.

[Equation587OriginalGluedNaturality](../Boltzmann/HardSphere/Equation587OriginalGluedNaturality.lean)
reads the same per-piece maps. The incoming law for the next piece and the
outgoing law for the current piece use the SAME recursive boundary map.
Their target labels agree, so injectivity of the actual target labeling
proves `interfaceCompatible`. The final root map is the identity on the
original literal H, yielding `coherentIso`. Its complete anchored candidate
isomorphism proves `glued_section` in the ORIGINAL quotient and root fiber.
The only cap is the original terminal cap already required by `glued`.
These structural statements require no deletion family.

[Equation587OriginalFiberNaturality](../Boltzmann/HardSphere/Equation587OriginalFiberNaturality.lean)
then proves `outputs_section` for the genuine finite output image and
restricts the SAME source equivalence to every complete actual fiber via
`fiberEquiv`. Distinct original indices and all fiber multiplicities remain.
Using the [complete original nested-weight transport](CHAPTER5_ORIGINAL_RECURSIVE_WEIGHT_NATURALITY_PROGRESS.md),
`ae_all_fiberWeights_reindex` gives ONE original-H conull set for every
complete fiber weight. Finiteness of the original source choices supplies
this set; no countability assumption on the target is needed. Every new
fiber index receives the transported actual edge conventions from its
unique old preimage. The new deletion family is derived from the supplied
old family. Arbitrary unchanged boundary families are not declared invariant.

The complete original source carrier, leaf realization, actual boundary
conventions, nested weight, genuine glued output, finite output image and
complete weighted fibers now have the transport laws stated above. The
subsequent [faithful target coverage](CHAPTER5_ORIGINAL_TARGET_COVERAGE_PROGRESS.md)
constructs original source witnesses for all original target classes. The
existence of the original deletion family on the unrestricted domain and
evaluation of each complete weighted fiber as the required target
contribution remain separate obligations. This batch does not prove (5.88), change its
coefficients, impose Full/consumed-free restrictions, add a source quotient,
or infer vanishing of any original term.

Strict frontend and all-public axiom audit evidence is recorded below.
The integration reviewer owns full-project verification and publication.

All five touched modules pass `--trust=0`, `warningAsError=true`,
`autoImplicit=false`, with default resources. Four modules are new; the
existing realization module only exposes its three unchanged readers.

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Equation587OriginalRecursiveRealization | ch5-original-realization-readers01 | 41.511 | 9df116510cc8b152fad9c42853d26ffeb8a80d06665053a2fd912a2cd1b11b24 |
| Equation587OriginalTreePieceTransport | ch5-original-tree-piece02 | 19.372 | b1a68ab481e4e1662582dc6866e1004cdbe54911adf7fe452d9eab29fa9eeb15 |
| Section5TerminalAnchoredCoherentIso | ch5-terminal-anchored-coherent02 | 16.722 | e6a8aa7aef5654dfa4db7d91f9056a60e10548f086387af80ec9ece69069438e |
| Equation587OriginalGluedNaturality | ch5-original-glued-naturality02 | 18.612 | 6991ff1f6a29f35dec32ca36eef325ae560b8f876202238a172e4799ce974418 |
| Equation587OriginalFiberNaturality | ch5-original-fiber-naturality02 | 16.926 | 4502c9c7d49f7d5f6ef47e6e0717668a48b90756f93161618fc2efdaf2dd363f |

The batch introduces 18 public declarations and audits all 25 explicit
public declarations in the five touched modules, including the realization
module's seven existing declarations. All module and declaration registrations
are unique. Frozen sources, receipts and the audit live in
`tmp/CHAPTER5_ORIGINAL_GLUED_NATURALITY_BATCH`.

The `ch5-original-glued-naturality-axioms01` audit passes in 16.046 seconds.
All 25 declarations use only `propext`, `Classical.choice` and `Quot.sound`.
Documentation links pass (968 files, 6914 local links), and
`git diff --check` passes. No new axiom, `sorry`, resource increase or
linter suppression was introduced.
