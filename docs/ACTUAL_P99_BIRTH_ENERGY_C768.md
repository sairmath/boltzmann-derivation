# C768: Actual P9.9 birth routing, energy cancellation and measurable image

## Source and exact scope

Locked Deng--Hani--Ma v3, printed94--95, (9.109)--(9.111), and printed71--74,
Definition8.12/Figure16/Remark8.17. PDF SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
ROOT read the complete relevant proof and all promoted sources.
No change to the original molecule, fixed-side labels, cut selections,
dimension, clocks or complete terminal family, including isolated empty edges.

The concrete tree and source geometry are proved here. A global
velocity-preserving selected-slot route on the SAME actual assignment
space remains a distinct consumer. In particular, finite structural
injection does not imply phase equality for arbitrary ambient assignments.

## Declarations, paper hypotheses, remaining premises and calls

M=Boltzmann.Molecule; E=Boltzmann.Estimates. Every explicit public declaration,
complete header/context, source hash and actual scratch receipt appears in
[transport](ACTUAL_P99_BIRTH_ENERGY_C768_TRANSPORT.json); private declarations
are excluded from both registries. [Formal manifest](ACTUAL_P99_BIRTH_ENERGY_C768_SHA256.txt).

| Module / actual declarations | Original or exact structural input / proved work | Downstream / residual |
|---|---|---|
| [ActualFixedCreationInjection](../Boltzmann/Molecule/ActualFixedCreationInjection.lean): M.ActualFixedCreationInjection.original_and_created_location_injective; createdFixedLocation_injective; disjoint_range_createdFixedLocation_retained | Actual CutTree and existing fixed/event carriers only. The actual fixed-origin decoder proves joint injection and disjointness; no bound, phase or no-overlap premise. | Used by ActualGlobalFreeFixedRoute. Shared anchor phase values may coincide; anchor labels are not asserted injective. |
| [ContractiveLinearFactorization](../Boltzmann/Estimates/ContractiveLinearFactorization.lean): E.ContractiveLinearFactorization.exists_contractive_factor_of_norm_le | Two genuine linear maps on ONE assignment module and uniform norm domination. Construct range factor and orthogonal extension with operator norm<=1, including zero dimensions. | Used by InjectiveEnergyCancellation. No supplied contraction P; the actual compatible linear assignment space/readback remains upstream. |
| [ActualInternalCopyRoute](../Boltzmann/Molecule/ActualInternalCopyRoute.lean): M.ActualInternalCopyRoute.internalFreeEdge; internalFixedCopy; internal_pair_original_ports; internalFixedCopy_injective; internalFixedCopy_not_endpoint_route; internal_velocity_eq_of_original_oSerial_copy | Actual internal omitted indices, same original top/bottom ports. Derives own-copy injection/disjoint endpoint kinds. Last theorem explicitly retains original O-serial copies. | Used by local created routing and compressed readback. The stronger O premise is not silently inferred for arbitrary assignments; later decoded-source theorem supplies a weaker exact route. |
| [ActualTerminalFreeBirth](../Boltzmann/Molecule/ActualTerminalFreeBirth.lean): M.ActualTerminalFreeBirth.createdFreeStar_form_and_original_bond; terminalRetainedFree_injective; terminalRetainedFree_form_and_phase; terminal_free_retained_or_birth | Literal created Output carrier, actual retained-free route and concrete inductive FreeBirth. All created free labels were original bonds; every terminal nonempty free position is retained or born in a specified actual child/node. | Used by ActualGlobalFreeFixedRoute. Phase readback of retained ends holds for all terminal tuples; born-copy equality is separate. |
| [ActualSelectedSingletonSlots](../Boltzmann/Molecule/ActualSelectedSingletonSlots.lean): M.ActualSelectedSingletonSlots.exists_selected_singleton_slots | Selected complete terminal components satisfy the actual whole-{3} predicate. Derives atomCount=1, original fixed side, unique H, same-side free F, opposite pair R, original-star injections and disjoint F/R ranges. | Used by ActualSelectedEnergyLedger. Choices precede dimension, normals and velocities; no singleton/positivity/orientation hypothesis is added. |
| [ActualVelocityImageVolume](../Boltzmann/Estimates/ActualVelocityImageVolume.lean): M.ActualVelocityImageVolume.exists_actual_tagged_velocity_image_volume | C767 actual tagged carrier (original ends plus bad edges), selected-positive and complement elementary-or-empty; L>=3, (6exp(2pi))^(9d)<=L, original X>=1 and displayed contraction. Finite coordinate cubes have Euclidean volume1. | Constructs measurable Y BEFORE x, with volume<=((6exp(2pi))^(5d))^N L^((1+8d max(0,Cv))K) product X_e^d. Does not produce the displayed P from an actual cutting assignment by itself. |
| [ActualCreatedFreeFixedRoute](../Boltzmann/Molecule/ActualCreatedFreeFixedRoute.lean): M.ActualCreatedFreeFixedRoute.exists_injective_created_free_to_fixed_copy | Every actual created nonempty free label, same affected class. Construct endpoint/internal own fixed copy injectively, chosen before source values. Exact velocity equality follows from original affected-bond diagonal only. | Used by global decoder. The diagonal has actual decoded/restored and regular-source producers, not an ambient AE restriction. Lowest-C incoming bond is not replaced by an external bottom end. |
| [ActualSelectedEnergyLedger](../Boltzmann/Molecule/ActualSelectedEnergyLedger.lean): M.ActualSelectedEnergyLedger.exists_selected_slots_and_energy_ledger | SAME actual selected slots. Fixed unit normals plus literal original C collision and two O-copy equations imply ONE sum E(F)+E(H)=E(R). Both original fixed sides are included; top-fixed uses collision energy in reverse. | Finite cancellation consumer. No local/summed energy premise, source law or contact support is assumed. The uniform opposite R includes both O copies; do not confuse it with a minimal exploration variant overlapping F. |
| [CompressedInternalCopyReadback](../Boltzmann/Molecule/CompressedInternalCopyReadback.lean): M.CompressedInternalCopyReadback.internal_phase_eq_of_originalAffectedBondDiagonal; internal_phase_eq_decoded_restored | Full own-copy phase equality from exact affected-bond diagonal, then EVERY actual compressed prefix coordinate and EVERY restored clock by the existing pointwise producer. | Local source-exact phase bridge; no all-O/contact/positive-dimension premise. A node-specific decoded source is not silently the source at every node of an ordinary-profile tree. |
| [ActualGlobalFreeFixedRoute](../Boltzmann/Molecule/ActualGlobalFreeFixedRoute.lean): M.ActualGlobalFreeFixedRoute.freeOriginDecode; freeOriginDecode_injective; freeOriginDecode_leaf/inl/inr; cutFreeRoute_original_iff; cutFreeRoute_created; freeOriginDecode_original_readback; exists_injective_new_free_created_route | Structural recursion on actual CutTree, not a new DAG or Prop-birth choice. Every terminal nonempty free label maps jointly injectively into original free ends OR actual CreatedEvent. New-free restriction gives distinct terminal fixed locations. | Supplies actual arbitrary-depth creation/nonduplication. SAME local copy choice and current/below tags are retained for phase transport. This is not a velocity readback theorem. Concrete carrier/choice definitions are also registered in transport. |
| [InjectiveEnergyCancellation](../Boltzmann/Estimates/InjectiveEnergyCancellation.lean): E.InjectiveEnergyCancellation.sum_energy_le_of_injective_readback; sum_energy_le_of_ledger; exists_contractive_factor_of_injective_ledger | Finite injective R→H+G, exact readback and one common ledger give E(F)<=E(G); uniform genuine linear f/g yield ONE P with norm<=1. All empty carriers remain. | Removes finite cancellation/linear extension once actual route and source readback are supplied. Does not manufacture those premises or claim full P9.9. |

## Remaining direct-paper step

Combine selected R routing with the actual unique selected fixed H and tagged
bad/original-end input. Prove its velocity readback on ONE intended assignment
space, then the proved cancellation and contraction feed the actual Y bound.
Tagged repeated input coordinates can be retained: enlarging input energy is
safe and their original C767 dimension/radius budget is proved. An equality
between tagged inputs and set-theoretic G is not a mandatory new task.

Existing generalCutAnchoredState_eq_phaseReader_glued and
generalCutAnchoredOutputState_eq_phaseReader already identify each actual
child state from its parent, fixed values and signed clocks. The remaining
source issue is identifying the reconstructed node with THAT node's same
decoded/restored compressed source, or using exact original regular-contact
support where its scope suffices. Original regular-contact propagates across
one whole cut by an existing theorem; its recursive actual-source application
is a concrete next route. It is not arbitrary selected-only assignment closure.

No source measure follows from support alone. No ordinary-profile identity is
a singular mixed-fixed operator identity. P9.9 parent, actual Q_M/partition
application, all allowed deletion/splitting sequences, P8.14/P8.18 and Section6
remain separate. First-five/newBFK/Sections12--15/Fable ownership is unchanged.

## Verification and reviewer handoff

Eleven formal modules,2139 lines,42 public/25 private,22 intended paths;
5032 imports/10897 internal edges/32396 blueprint/30244 audit.
All current scratch hashes have actual strict-zero rows:
trust=0, warningAsError=true, autoImplicit=false. ROOT repaired only actual
elaboration failures; already-passed current-hash siblings were not rerun.
Promotion preserves every proof/header/context/EOF byte except scratch import
replacement and one removed uncompiled-status line. Private declarations
are excluded from registries; concrete public definitions are included.
Production89223 completed actual0: build105.007s and all13 actual-path strict
checks225.271s. ROOT receipt QA076849 PASS: exact compiler/frozen sources,
30244 unique audit declarations and only standard Lean axioms. Strict-results
SHAa89bfc22e2af7c45e4b503286cc17d55faec092584ec74589b33aae9b3e9edaa;
production tree79f5485e21137cfd6b7ce3c53994978baa7b173d.
Only six evidence documents change afterward. One unchanged full verify is
next; no C768 verified commit/push is claimed yet.

C767 predecessor95626aae is already verified/pushed. Its unchanged final full
retry92419 actual0/112.186s/all10 and finalizer66506 actual0 supersede the old
pending-full wording in its committed pre-final evidence. Do not rerun it.

Reviewer receives [NODE_CLOSURE_QUEUE](NODE_CLOSURE_QUEUE.md), this proof map,
the frozen transport/header/source hashes, actual receipts and verified commit.
Review only changed nodes; report node + declaration + original-hypothesis or
downstream-call discrepancy. ROOT does not overwrite reviewer-owned MAIN
BLUEPRINT.md/README.md/BLUEPRINT_STATUS.md or the protected work split.
