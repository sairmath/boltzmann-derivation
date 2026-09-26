# Actual fixed-layer separating O-deletion and terminating refinement prefix

## Paper step and actual consumer

Definition 12.8(1), printed page 137, deletes O-atoms that disconnect two
cyclic clusters. Proposition 12.9, proof parts 1--2, uses the resulting
separation and the auxiliary forest to justify stopping with one cyclic
cluster per component. The authority is arXiv:2408.07818v3, PDF SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

The actual one-step consumer in
`Boltzmann/Molecule/ODeletionExactLayerSeparation.lean` is
`MoleculeData.exists_canonicalODeletion_separating_exactLayerLines`.
It takes the original well-formed full molecule, one physical layer, its
auxiliary forest, and two original occurring lines whose cluster owners
are different but lie in the same complete layer component. It constructs
an original layer O-atom and its canonical certified replacement-edge
deletion, and proves the SAME mapped lines are disconnected in the target.

There is no caller-supplied graph connection, path, selected site, splice
admissibility, target molecule, target correspondence, or separation result.
The theorem applies in particular to distinct cyclic cluster owners, but
does not need positivity to prove this one-step geometric separation.
Fullness belongs to the original whole molecule, not an artificial full
temporal cut. The physical layer is transported by the deletion's actual
bounds equality. No arbitrary ambient surviving-edge model is used.

## Exact producer chain

All declarations below are in namespace `Boltzmann.Molecule`, except the
explicit finite-multigraph theorem in `Boltzmann.Combinatorics`.

| Source | Explicit public declarations | Actual role |
| --- | --- | --- |
| `Molecule/ActualODeletionPrefixReaders.lean` | `ODeletionPrefix.retainedAtomEmbedding`, `lineEquiv`, `atomOnLine_retainedAtomEmbedding_iff`, `atomKind_retainedAtomEmbedding`, `atomLayer_retainedAtomEmbedding` | Reads every final retained atom and original particle line through the actual partial prefix, including remaining O-atoms and empty prefixes. |
| `Molecule/ODeletionExactLayerReaders.lean` | `ODeletion.exactLayerLineEquiv`, `exactLayerLineEquiv_val`, `exactLayerLineEquiv_symm_val`, `atomOnExactLayerLine_atomEquiv_iff`, `exactLayerCAdjacent_iff`, `exactSameLayerCluster_iff`, `exactLayerClusterEquiv`, `exactLayerClusterEquiv_clusterOfLine` | Produces physical-layer incidence and exact C-cluster transport from the actual surgery. No full-source or forest premise is used. |
| `Molecule/ODeletionExactLayerComponents.lean` | `ODeletion.exactSameLayerComponent_iff_auxiliary_erase` | Target complete connectivity is exactly original auxiliary connectivity after erasing the SAME O-edge, not a claimed component equivalence. |
| `Molecule/Cutting/FiniteMultigraphForestSeparatingEdge.lean` | `FiniteUndirectedMultigraph.exists_edge_erase_not_sameComponent_of_isForest` | Produces a literal separating edge from distinct connected vertices of a finite multigraph forest. The path is proved internally. |
| `Molecule/ODeletionExactLayerSeparation.lean` | `MoleculeData.exactSameLayerComponent_auxiliary_sameComponent`, `exists_canonicalODeletion_separating_exactLayerLines` | Produces original auxiliary connectivity from original C/O incidences, then invokes the actual canonical surgery and erased-edge theorem. |
| `Molecule/ODeletionExactLayerAuxiliaryGraph.lean` | `ODeletion.exactLayerRetainedOAtomEquiv`, `exactLayerAuxiliaryClusterEndpoints_map`, `exactLayerAuxiliaryGraphIso`, `exactLayerClusterGraphIsForest_target` | Constructs the literal retained O-edge equivalence and unordered endpoint law, then derives the actual target forest from the source forest. |
| `Molecule/ActualLayerRefinementPrefix.lean` | `ODeletionPrefix.IsExactLayerRefining`, `MoleculeData.exists_actualExactLayerRefiningPrefix` | Constructs a finite actual legal prefix and proves terminal uniqueness of current positive-rank cluster owners within each complete component. |

The erased graph retains all original cluster vertices. Literal O-edge
identities, loops, parallel edges, reflexive empty-line cases, and original
cluster owners are preserved throughout. The canonical surgery uses the
existing source-full splice-admissibility theorem, not a new certificate.
Its target auxiliary forest is also produced internally: the actual port
map proves the complete unordered endpoint equation, and the resulting
carrier-exact graph isomorphism transfers the erased-source forest. This
supplies the forest input needed at a subsequent actual refinement step.

The final existence theorem consumes the actual separator and forest
producer recursively. Every recorded step lies in the same transported
physical layer and separates two THEN-CURRENT distinct positive-rank
cluster owners. Fullness follows from the existing actual deletion law.
The existing strict decrease of the total O-atom count proves termination.
Thus the target, actual prefix, bounds equality, every-step legality and
terminal condition are outputs, not caller certificates. An identity prefix
is allowed precisely when no such pair needs separating; all-O normalization
is neither used nor required.

## Reviewed frontend deliveries

The independently developed sixth frontend delivery is integrated from
fixed commit `2352f0da32b12f92715f14f558e1b5c8dfe1f1ea` by exact source copy;
its historical branch ancestry is not merged. Its source is
`HardSphere/Section5PhysicalSplitAllowedPrimePair.lean`, namespace
`Boltzmann.HardSphere.Definition510Equation525526PhysicalSplitBoundary`.

Its six public declarations are `retainedSourceDeletedEdgeEmbedding`,
`retainedSourceDeletedEdgeEmbedding_of_mem`,
`retainedSourceDeletedEdgeEmbedding_on_line`, `retainedAllowedPrimePair`,
`retainedAllowedPrimePair_first_source`, and
`retainedAllowedPrimePair_second_source`. The actual restriction and creation
trace supply the original raw-edge decoder, line reader and both oriented
allowed-prime endpoints for the SAME arbitrary certified stored cluster
family. The actual split, regular retained certificate and separate original
forest Case-1 condition remain inputs. This is not the dynamic equation
(5.29) realization or Proposition 3.25. All 168 existing dependency sources
are unchanged; no worker cache is copied.

The seventh delivery at `ca50f893522a9dec75a7c5a72e76429100b97698` adds
`HardSphere/Section5PhysicalSplitRetainedBoundary.lean` in the SAME namespace.
Its public theorem `retainedSelectedOAtom_source_pair` proves the complete
unordered original source pair for each actual retained selected O-atom.
The public definition `retainedEquation529Boundary` uses that theorem and
the sixth delivery to construct the existing retained boundary itself.
Rerooting uses only its actual incidence and label agreement, not equality
of entire molecule data. Repeated cluster owners are retained.

The supplied equation-(5.10) cluster family, regular retained certificate,
separate original Case-1 smallness, rule, truncated and associated dynamics,
and the interaction-context builder under BOTH genuine cluster events remain
explicit. No dynamic-context producer, full equation-(5.15), or P3.25 closure
is claimed. The existing `allowedPrimeFactorLocality_proved` already supplies
locality for any such boundary; it is not a new missing assumption or a new
wrapper theorem in this checkpoint. Existing dependency sources are unchanged.

## Remaining internal work

This checkpoint constructs the actual terminating deletion loop in the
stated then-current-rank scope, not complete Definition 12.8 or Proposition
12.9. Cyclic-cluster C-skeleton/rank transport BACK TO ORIGINAL clusters,
the original-rank deletion-count bound, thin-layer assignment and the other
printed clauses remain separate. The old `Opt1Geometry` all-original-port
closure conditions still have no actual refinement/cut realizer; they are
not supplied by this deletion theorem.

The S3 quantitative bound, later native Run/Tally/Four comparison, original
P12.18, the full P3.25 expansion, P6.2 and Theorem 1 remain internal. Chapter
12 is ACTIVE, NOT CLOSED. Necessary Chapter 13 work serves it; whole Chapters
13, 14 and 15 remain scheduled in that order. Only the already agreed
Alexander/BFK certificates are external.

## Verification and publication

Exact scratch-source strict checks have completed with default proof
budgets and `--trust=0 -DwarningAsError=true -DautoImplicit=false`.
Earlier elaboration failures are retained; accepted repairs changed only
definition unfolding, an explicit dependent cast, current tactic syntax,
or one necessary public API import. Public declarations
are registered exactly once and private declarations are excluded at staging.
C879 production completed with actual exit zero: combined build 107.488s
and nine current strict checks 189.346s (seven ROOT sources, umbrella and
public audit). Two exact worker source checks are separately reused.
Completion SHA256 4873d77fdfcbfd80ec1d8c20112033bb64294fbf296dd27f4e28cf65e353eaff;
independent receipt QA PASS 12ea53201c46cfa7399781da2b1010526d94a5117e8f6f25a66beb426e248d68.
The complete ordered 38,546-entry audit contains only standard Lean axioms.
Unchanged final full verification and commit/push remain pending at this record.
The first unchanged full gate exited 1 after 36.013s at the import-layer
check: the forest separator's initial file location imported a higher layer.
The unchanged proof was relocated into Molecule/Cutting; only its consumer's
import and generated/source-map paths changed. No verification policy changed.
The failed full log is retained at SHA256
a902827ecfde2ad09e5df1e5ea25e65fcc2336b97fa4af56172b176929beb047.
Corrected production completed with actual exit zero: build 61.854s and
four fresh strict checks 95.397s (two affected sources, umbrella, public audit).
Five unchanged ROOT source checks and two worker source checks are reused
separately, not relabeled as fresh corrected-tree checks. Completion SHA256
c8ae1b85d9c47e517fb3de73bba977fd06f67ed23b11ac89a6e546e2ccf708a0;
independent corrected receipt QA PASS
6ab87ba8a4ba895adf64d9380107c28d7f0a0b01f8bd3e3c8caabfac160fe4f3.
The complete ordered audit remains standard-axiom-only. Corrected unchanged
full verification and verified publication remain pending at this record.
