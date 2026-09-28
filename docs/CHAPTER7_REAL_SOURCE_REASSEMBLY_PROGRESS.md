# Chapter 7: original real-source structural reassembly and exact matching

Source: the layer assembly in Proposition 7.2, proof parts 2--4, printed
page 63, using the already implemented actual cut/reassembly in (5.88).
The original real scales and quantitative estimates remain unchanged.

[Proposition72AuxiliaryStructuralCaps](../Boltzmann/Molecule/Section10/Proposition72AuxiliaryStructuralCaps.lean)
constructs one common auxiliary Proposition325Parameters family. A finite
maximum dominates every ceiling of the original real particle and cluster
caps over the full layer interval. The existing natural recurrence, with
positive auxiliary dimension, propagates this lower bound to all auxiliary
caps. The recollision cap is also dominated. Each original regular-F
representative is proved to satisfy every auxiliary exact-F membership
clause on the SAME original molecule, including the complete all-line
lifespan, root, forest and descent clauses.

This family is common to all original real-source representatives for the
fixed scales, so in particular it works for any two representatives being
compared. The auxiliary epsilon is exp of the negative auxiliary cap;
it is distinct from the original source epsilon and is used ONLY to call
the structural reassembly API. No auxiliary epsilon, dimension or cap is
substituted into the original count, molecule size or rho. Only inclusion
is proved; the real and natural families are not identified.

[Proposition72RealScaleStructuralReassembly](../Boltzmann/HardSphere/Proposition72RealScaleStructuralReassembly.lean)
applies the existing complete reassembly theorem to this proved membership.
The resulting sequence consists of the same original actual cuts. Full
MoleculeDataIso and PhysicalLabeledMoleculeIso recover the original molecule
and ALL its particle labels. This reuses the existing whole line/edge/port
reconstruction and root/link fields; none is reconstructed a second time
or supplied as a target-isomorphism premise.

[Proposition72ActualMatchingInterface](../Boltzmann/HardSphere/Proposition72ActualMatchingInterface.lean)
proves that the lower subset of the actual counted matching is exactly the
complete cut-root carrier. Its actual matched partner is exactly the
existing cut-sequence interface partner, by the original raw-line readback
and injectivity of the original physical labels. This connects the matching
code to the precise interface used by the existing global reassembly.

The remaining assembly must use equality of all common piece and matching
codes to prove the global quotient injection, preserve terminal root
labelings, and combine the estimates at the original real scales. The
four-family Proposition 7.2 and Proposition 7.5 are not completed here.

All three modules passed strict trust-zero, warnings-as-errors and
no-autoImplicit checks at default resources. Public-axiom and scoped
registration/documentation receipts are frozen with successful source
hashes in `tmp/CHAPTER7_REAL_SOURCE_REASSEMBLY_BATCH/review_manifest.json`.
Independent integration review remains separate from author checks.
