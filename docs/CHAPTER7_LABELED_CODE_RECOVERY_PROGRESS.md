# Chapter 7: actual complete code equality recovers the original labeled class

Source: root labeling in Definition 3.3, printed page 26, and Proposition
7.2, proof part 2, printed page 63. Only the terminal root particles are
labeled in the code; no intermediate-root or non-root labels are added.

[Proposition72RootLabelCoordinates](../Boltzmann/HardSphere/Proposition72RootLabelCoordinates.lean)
records the actual terminal root-label assignment as pairs of common line
coordinate and literal original label. Its cardinal is the exact root
count, and its graph lies in the fixed label fiber H. The WHOLE ambient
finite graph carrier has at most `(P * H.card)^s` choices, including all
zero cases. Equality of two actual graph codes proves the terminal label
law for the same already decoded original line map.

[Equation588TerminalRootLabelNaturality](../Boltzmann/HardSphere/Equation588TerminalRootLabelNaturality.lean)
provides the minimal input generalization of the existing candidate root
label theorem: the piece maps need complete MoleculeDataIso data, while
ONLY the terminal piece must preserve its root labels. The proof reuses the
existing full terminal-root equivalence and actual piece-line naming laws.
It introduces no intermediate label assignment or label-preservation premise.

[Proposition72LabeledCodeRecovery](../Boltzmann/HardSphere/Proposition72LabeledCodeRecovery.lean)
combines the actual root-label graph readback with the preceding full
code-derived piece maps and PROVED native matching square. The original
source-derived label kernels and complete physical reassembly give an
actual LabeledMoleculeIso between the two ORIGINAL representatives, hence
the same original exact-F quotient class. Every primitive/data field,
initial-link endpoint, interface and terminal root-label law is derived
from the displayed equal actual codes. No target isomorphism, class equality
or compatibility conclusion is assumed. Non-root labels may differ.

The common auxiliary structural parameter from the preceding batch applies
to all original real-source regular-F representatives, so this decoding
route preserves the same original labeled equivalence. A full bounded
finite dependent code carrier and its ORIGINAL real-scale total estimate
remain necessary. The other three families in Proposition 7.2 and the
actual geometric/physical integral identity in Proposition 7.5 also remain
unfinished. This batch does not assert the complete proposition or chapter.

All three modules passed strict trust-zero, warnings-as-errors and
no-autoImplicit checks at default resources. Public-axiom and scoped
registration/documentation receipts are frozen with successful source
hashes in `tmp/CHAPTER7_LABELED_CODE_RECOVERY_BATCH/review_manifest.json`.
Independent integration review remains separate from author checks.
