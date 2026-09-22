# C767: Actual P9.9 exploration and quantitative velocity-image cover

## Scope and source

Locked Deng--Hani--Ma v3, printed pp94--95, Proposition9.9 and (9.109)--(9.111);
Definitions8.2--8.3/8.12 and Figure16 supply the literal cut-edge meanings.
PDF SHA256: 61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
ROOT read the complete relevant proof and pp70--73. This batch removes
specific carrier/counting/cover obligations, not the full parent P9.9.

The source molecule, arbitrary actual CutTree, ALL complete terminal
components and original fixed/free labels remain. Selected terminals have
positive atom count; unselected terminals are elementary or empty. These
are the exact displayed structural inputs to the quantitative application;
their derivation at each paper operation-sequence input is not assumed done.

## Actual declarations, paper hypotheses and downstream uses

Namespace abbreviations: M=Boltzmann.Molecule, E=Boltzmann.Estimates.
All explicit public declarations are registered exactly once; private helpers
are excluded. Full headers, context, source hashes and strict receipts are
in [transport evidence](ACTUAL_P99_EXPLORATION_COVER_C767_TRANSPORT.json);
formal source hashes are in [manifest](ACTUAL_P99_EXPLORATION_COVER_C767_SHA256.txt).

| Actual module / declarations | Proved implication and paper correspondence | Downstream / unchanged residual |
|---|---|---|
| [GeneralCutReachedFreeEndpoint](../Boltzmann/Molecule/GeneralCutReachedFreeEndpoint.lean): M.GeneralCutReachedFreeEndpoint.reached_free_endpoint_cases; singleton_lowest_endpoint_copy_reads_incoming_anchor | Nonoriginal, noninternal actual free ends are classified at top or last-selected-down endpoints, with the literal omitted endpoint fixed copy and original phase labels. | Used by ActualExplorationFrontier. Eligibility for all global selected slots remains; lowest-C incoming anchor is not silently replaced by an external bottom edge. |
| [ContractiveBoxImageCover](../Boltzmann/Estimates/ContractiveBoxImageCover.lean): E.ContractiveBoxImageCover.volume_sum_sq_sublevel_le; card_unit_cells_meeting_ball_le; exists_unit_box_cover_of_l2_contraction | Product Gaussian integral and disjoint unit cells bound finite Euclidean-ball image covers by exp(2pi)^(F+G). Includes zero dimensions. No supplied covering theorem. | Used by anisotropic cover. A displayed contraction remains input; no global exploration law is inferred. |
| [ActualTerminalAtomBudget](../Boltzmann/Molecule/ActualTerminalAtomBudget.lean): M.ActualTerminalAtomBudget.sum_terminal_atomCount; selected_card_le_atomCount; terminalCount_le_atomCount_add_complement | Exact atom partition across ALL terminals; selected positive components number at most N, all terminals at most N+K. | Used by ActualVelocityCoordinateBudget. Empty components are not erased or declared positive. |
| [ActualElementaryEdgeCap](../Boltzmann/Molecule/ActualElementaryEdgeCap.lean): M.ActualElementaryEdgeCap.terminal_edgeCount_le_four_atoms_or_one; terminal_edgeCount_le_eight_of_elementary_or_empty; sum_unselected_terminal_edgeCount_le_eight_mul | Actual complete zero-atom component has one empty edge; nonempty component edge count at most 4N; literal elementary-or-empty shapes give total bad-edge count at most 8K. | Used by coordinate budget and actual cover. Full input elementary classification remains upstream cutting work. |
| [ActualExplorationFrontier](../Boltzmann/Molecule/ActualExplorationFrontier.lean): M.ActualExplorationFrontier.EndpointRoute; reached_free_has_endpoint_route; endpoint_route_left_unique; exists_injective_endpoint_frontier | The route relation names actual endpoint/copy geometry; existence and injectivity are proved, not supplied as an invariant. | Used by ActualTerminalFixedInjection. Endpoint fixed-copy injectivity does not imply shared anchor injectivity or global energy domination. |
| [AnisotropicContractionImageCover](../Boltzmann/Estimates/AnisotropicContractionImageCover.lean): E.AnisotropicContractionImageCover.exists_rounded_unit_box_cover; exists_anisotropic_unit_box_cover_of_l2_contraction | Finite translated grid construction, exact ceil-width product, then width>=1 yields (3exp(2pi))^(F+G) times the width product. | Used by ActualVelocityBoxCover. Negative/zero/empty dimensions remain handled in the rounded statement. |
| [ActualTerminalEmptyBudget](../Boltzmann/Molecule/ActualTerminalEmptyBudget.lean): M.ActualTerminalEmptyBudget.original_emptyEndEdges_card_le_unselected_terminals | Original empty edges inject into distinct zero-atom complete terminals outside the positive selection; derives empty-edge count<=K. | Used by actual original-end bound. No assumed global terminal count or lost isolated edge. |
| [ActualVelocityCoordinateBudget](../Boltzmann/Estimates/ActualVelocityCoordinateBudget.lean): M.ActualVelocityCoordinateBudget.original_endEdges_card_le_four_atoms_add_complement; scalar_coordinate_count_le; coordinate_exponential_le_original_loss | Original end count<=4N+K, actual tagged dimension<=5dN+9dK, C^(dimension)<=C^(5dN)L^K when C^(9d)<=L. | Used by actual anisotropic cover. The tagged sum is not an equality with the paper's union G. |
| [ActualTerminalFixedInjection](../Boltzmann/Molecule/ActualTerminalFixedInjection.lean): M.ActualTerminalFixedInjection.terminalRetainedFixed_injective; exists_injective_terminal_endpoint_frontier | Literal original fixed positions stay injective under arbitrary-depth actual cuts; endpoint-copy injection composes through the fixed subtree. | Next global creation/birth routing, not an assumed extension law. Distinct cut-node creations require their own proof. |
| [ActualVelocityBoxCover](../Boltzmann/Estimates/ActualVelocityBoxCover.lean): M.ActualVelocityBoxCover.exists_actual_tagged_velocity_box_cover | For actual scalar coordinates d times (original ends PLUS tagged bad edges), construct boxes before x; preserve original X_e>=1 and all bad-edge cutoff L^Cv. Count <= ((6exp(2pi))^(5d))^N L^((1+8d max(0,Cv))K) product X_e^d. | Requires L>=3, (6exp(2pi))^(9d)<=L, displayed contractive P, positive selected atoms, elementary-or-empty complement. Uniform d,Cv/L threshold precedes molecule. No physical Q_M identification or completed Y-volume parent claimed. |

## Exact remaining P9.9 proof

For the selected singleton {3} components, sum the original C two-to-two
energy equations and O serial-copy equations ONCE per component. A literal
injective, velocity-preserving route from their two right-hand-side free
slots into selected fixed positions together with G permits simultaneous
fixed-energy cancellation and proves (9.111). Repeated anchor phase values
are allowed; their equality is not edge-identity or injectivity.

The actual endpoint injection proved here is one prerequisite. Internal
omitted-O simple pairs need their own self-fixed route; inherited serial ends
need their earlier birth/original-end provenance. Then derive a single linear
contraction for every compatible assignment, not just one velocity vector.
Exact input-coordinate adaptation, Y-volume and complete allowed deletion/
splitting/cutting sequences remain downstream. Distributional identities are
allowed where the paper uses them; no arbitrary Borel or universal Delta
theory is added.

## Verification and transport

Ten formal modules,1791 lines,24 public and15 private declarations.
21 intended paths;5021 umbrella imports/10880 internal edges;
32354 blueprint declarations/30202 unique audit declarations.
All final scratch hashes have actual completed strict-zero rows under
--trust=0 -DwarningAsError=true -DautoImplicit=false. Failed elaboration
attempts and later failed siblings remain recorded; none is called a whole
successful batch. No proof/header/context changes occur in promotion:
only exact scratch-import replacement and removal of one uncompiled-status
line. The parser closes two legal outer anonymous sections only in its
inventory input, without altering any Lean source bytes.

Production18270 completed actual exit0: build95.916s and all12 actual-path
trust0/warningsAsError/autoImplicitfalse checks209.274s. ROOT receipt QAef9736
PASS: exact frozen sources/compiler,30202 unique audit entries and only
standard Lean axioms. Strict-results SHA256
2ed6e809c787516b059e633f3ad244ce10144a2e5b9de216f8a2040f858bf0af;
production treec1b5b08e14a2d03ee47275ae8bd76207acce20b7. Only six evidence
documents change afterward. One unchanged full scripts/verify.sh is next;
no C767 full result, commit or push is claimed here yet.
C766 is already verified/pushed0ae068f995ea219292b447e584904bb13cd898c6;
its final unchanged full exit0/115.991s log is
e5ed298b4764b50a2380b8e7662907a039ae4107585bff67a1ca57a4322b2332.
Do not repeat those successful checks.

## Reviewer handoff

[Node queue](NODE_CLOSURE_QUEUE.md) is ROOT's execution ledger. The reviewer
receives this proof map, complete header/source hashes, actual gate receipt
and verified commit. Reply with node + declaration + paper-premise/call-site
discrepancy. Only changed nodes need review; parent and child progress are
not added. The reviewer-owned BLUEPRINT/BLUEPRINT_STATUS/README and protected
work-split edits stay untouched. First-five, new BFK, Sections12--15 and
Fable counting ownership remain external; none is a new free internal axiom.
