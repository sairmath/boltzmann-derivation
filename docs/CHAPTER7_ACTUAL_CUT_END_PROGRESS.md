# Chapter 7: exact ends of the decoded actual cut lines

Source: Proposition 7.2, proof parts 2 and 3, printed page 63, and the
unique-end property in Definition 3.6. The complete actual cut-code decoder
now has public preservation laws for C/O atom kinds, all edge forms and
the exact original bottom and top ends of every recovered particle line.

[LocalPortIncidenceEnds](../Boltzmann/Molecule/LocalPortIncidenceEnds.lean)
uses the complete primitive maps, their port incidence and side laws, and
the edge-form law to prove end-on-side preservation in both directions.
The already proved original line-owner law and unique-end certificates
then recover the exact bottom and top edges. Empty lines retain their
same original edge at both ends. No full molecule isomorphism or endpoint
compatibility is assumed.

[Proposition72ActualCutEndDecoding](../Boltzmann/HardSphere/Proposition72ActualCutEndDecoding.lean)
supplies the required form law from the actual code decoder, proves the
original C/O kind law, and applies the end recovery to the existing actual
temporal cuts. These are the same decoded atom, edge and line maps as in
the preceding batch, with no replacement chosen from equal cardinalities.

The next assembly reuses the existing complete
[LayerCutCandidateIsomorphism](../Boltzmann/HardSphere/LayerCutCandidateIsomorphism.lean)
and compatible-piece
[Equation588PiecewiseCandidateMoleculeIso](../Boltzmann/HardSphere/Equation588PiecewiseCandidateMoleculeIso.lean)
results. The current cut code still needs its root marks and initial-link
coordinates, and the adjacent matching must supply the actual compatibility
square. The existing source-reassembly theorem's natural-parameter API also
needs a justified structural adapter for the original real-scale source;
no equality of those parameter families is inferred. The whole quotient
count, four-family Proposition 7.2 and Proposition 7.5 remain separate.

Both modules and seven public declarations passed strict trust-zero,
warnings-as-errors and no-autoImplicit checks at default resources. Public
axioms are standard only. Frozen successful receipts, source hashes and
scoped documentation/registration checks are in the local
`tmp/CHAPTER7_ACTUAL_CUT_END_BATCH/review_manifest.json`.
Independent integration review remains separate from author checks.
