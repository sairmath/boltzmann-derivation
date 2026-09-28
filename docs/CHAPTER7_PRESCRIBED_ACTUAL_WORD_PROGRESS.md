# Actual prescribed words and a global collision bound

[Section15PrescribedActualWord](../Boltzmann/HardSphere/Section15PrescribedActualWord.lean) proves that every finite regular horizon of a genuine computed-prescribed certificate has a successful matching word. Each actual event supplies its next-atom gate from the certificate's physical collision law. The existing chronological-prefix theorem identifies the same strictly preceding history. The last event supplies a successful prefix and its genuine next-atom witness, which constructs success for the entire word; the empty word is handled separately. Repeated particle pairs and zero-time collisions are retained.

The existing Chapter-5 relational replay and its cardinality theorem then construct a completed original atom subset whose cardinality is exactly the actual strict collision count. That count is bounded by the original ambient atom carrier. No matching-success, geometric assembly or associated-reduction premise is supplied.

[Section15PrescribedGlobalCollisionBound](../Boltzmann/HardSphere/Section15PrescribedGlobalCollisionBound.lean) applies the same horizon bound to every finite subset of the whole collision-time set: such a subset lies below a larger query. An infinite set would contain a finite subset of one larger cardinality. Thus the complete event set is finite, with cardinality at most the original atom count. For an arbitrary certificate, all-horizon regularity is explicit. For the already constructed finite selector, that regularity is supplied internally by its same selected certificate and existing local finiteness theorem.

## Verification and reuse

Both new modules passed strict default-resource checks with trust zero, warnings as errors and no automatic implicit parameters. All six public declarations passed one standard-three-axiom audit. Exact source, dependency and audit receipts are in `tmp/CHAPTER7_PRESCRIBED_ACTUAL_WORD_BATCH`; both failed first attempts are preserved before repair.

Seven missing old compiled dependencies were reused from the verified integration source `538100c0b8c688802c358bf9f1cda35d09ca8962`, after matching all 351 transitive source files, the toolchain, package manifest and object hashes. No old proof was rebuilt and no upstream object or trace was modified. Actual chronology, relational replay and cardinality are reused, not reconstructed as a separate event calculus.

This supplies successful actual finite words and the global original-atom collision cap for the computed prescribed rule. Its equality with the Chapter-5 computed replay rule was proved in the preceding reconciliation batch. The original geometric Definition-3.17 identity, physical-flow/indicator measurability and (7.8) sign comparison remain separate. No chapter or Proposition-7.5 closure is inferred.
