# C771: overlap-only cut-route recovery and actual velocity image

Locked authority: arXiv:2408.07818v3, printed pp.71--73 and 94--95,
Definition 8.12 and Proposition 9.9/(9.109)--(9.111).
The original ordered O phase copies now suffice for the actual cut-tree
route, contraction and measurable velocity image. No original radial
contact, C scattering, epsilon or supplied child-diagonal premise remains.
This removes genuine stronger premises; it does not assert that arbitrary
associated/profile variables satisfy the remaining exact copy equations.

## Actual declarations, original hypotheses and downstream calls

All declarations below have namespace prefix `Boltzmann.Molecule`.
No new assumption record or conclusion-shaped oracle is introduced.

| Production declaration | Exact premise / paper correspondence | Proved conclusion and actual downstream call |
|---|---|---|
| [CompressedPrefixRightInverse](../Boltzmann/Molecule/CompressedPrefixRightInverse.lean): `decodeCompressedPrefix_compressPrefix_of_consumed_agree`, `decodeCompressedPrefix_compressPrefix_eq_iff` | The actual omitted Bool branches equal their causal incoming phases from the SAME earlier prefix. | Exact recovery of the entire history, and necessity as well as sufficiency. Bottoms, all signed clocks and complementary branches remain arbitrary. This identifies the precise recovery locus for the compressed source/child-history application; it is not used to assert arbitrary-history recovery. |
| [GeneralCutOverlapCopyTransport](../Boltzmann/Molecule/GeneralCutOverlapCopyTransport.lean): `originalAffectedBondDiagonal_of_overlapCopies`, `anchored_output_overlapCopies` | Ordered phase copying at every ORIGINAL O atom. Existing literal cut data and well-formedness only. | Derive the current consumed-bond diagonal, then propagate the SAME copy condition to both actual anchored outputs, before any future cut is selected. Consumed-branch residual identities and original/output phase-pair transport are the proof. Called by the next row. |
| [ActualOverlapFreeRouteReadback](../Boltzmann/Molecule/ActualOverlapFreeRouteReadback.lean): `terminal_phase_eq_decoded_origin_of_overlapCopies` | SAME original O copy locus, exact cut tree, fixed parameters and input. | Structural tree induction supplies actual terminal free-phase equality with its decoded original end or specified created fixed anchor. Every recursive child copy premise is derived by the preceding row. Called by the selected-route theorem. |
| [ActualOverlapSelectedReadback](../Boltzmann/Molecule/ActualOverlapSelectedReadback.lean): `exists_injective_selected_route_with_overlap_phase` | Existing unique-fixed/free-R slot geometry and original-star injection. | ONE injection R to H/original ends/ALL bad edges precedes dimension and source assignment. On the original O copy locus, all three target cases read the SAME actual phase. Called by compatible-source membership. |
| [ActualOverlapCompatibleSource](../Boltzmann/Molecule/ActualOverlapCompatibleSource.lean): `exists_injective_route_with_overlap_compatible_source` | Above geometry/copies and the printed SELECTED C/O equations (9.109). | Derive membership of the actual original-edge velocity assignment in the already constructed homogeneous linear space. Original fixed values remain variables. No readback, energy or contraction premise is supplied. Called by the private contraction proof in the next module. |
| [ActualOverlapVelocityImage](../Boltzmann/Estimates/ActualOverlapVelocityImage.lean): `exists_overlap_selected_velocity_image` | Selected whole-{3} terminals; selected unit normals; unselected elementary-or-empty terminals; X >= 1; displayed L/log threshold; original-end and bad-edge velocity bounds. | Choose actual slots/route before analytic assignments, then ONE contraction and measurable Y before original presentations/fixed values/inputs. On the copy locus and printed selected equations, literal selected F lies in Y with the original radius product and N/K/log volume bound. Uses existing compatible-space energy cancellation and isometric tagged cover. |

The last volume is at most
`((6 * exp(2*pi))^(5*d))^N * L^((1 + 8*d*max(0,Cv))*K) * product(X_e^d)`.
N is the original atom count. K counts all unselected terminal components,
including isolated empty components; every bad-terminal edge is retained.
The explicit threshold is `(6 * exp(2*pi))^(9*d) <= L`, with L >= 3.
The original logarithmic application sets L = |log epsilon|. Zero flattened
dimensions, repeated underlying labels in the tagged input, and all real
Cv are handled by the existing proved cover, not by a new injectivity claim.

## Remaining premises and node labels

P9.9 remains **partial**. The phase-copy locus is strictly less restrictive
than full regular contact but is not automatic on arbitrary original edge
coordinates or finite mollified profiles. A selection-specific vector
measure proves only that selection's consumed equations, not all O copies.
A full actual source application must derive the needed invariant on its
OWN finite vector-Dirac composition, or use the exact smaller tree-wide
consumed-mask locus. Local deterministic O kernels alone do not identify
another singular measure.

Selected (9.109) C equations and the O alternative are original printed
hypotheses; do not invent a missing all-node normal producer.
C1791's exact prefix criterion does not imply all future child masks are
contained in the current mask. Full legal deletion/splitting, actual Q_M
and Q_M1_P, native mixed-fixed composition, and downstream Section 6 remain
separate applications. No full P8.14/P8.18/P9.9/P6.2/Theorem 1 closure.

## Verification / reviewer handoff

C770 COMPLETE/PUSHED `2047570bd545c0fd7533ec41212cc227c5e9f4e8`,
tree `627a15e662b9bace9857e790478f363a907b0033`. Production44253 actual0,
build57.916s/all5strict120.904s; unchanged full29705 actual0/114.392s,
log e86d4155b6306fdc918e61744bb507d8b7e8ef1c2324224fcb437f3fc97100b9;
finalizer13035 actual0, safe main FF/ordinary push/exact readback.
This supersedes historical pending-C770 prose in earlier records.

C771 six modules1039L/8public6private;17paths5051imports10944internaledges,
32434blueprint30282audit. Scratch1791 strict0/16.359s reused unchanged;
serial79296 actual0:1792 13.493s,1793 30.120s,1794 16.103s,
1795 16.075s,1796 18.041s. ROOT full source/paper review; exact
import/status-only transport preserves complete declaration/header/proof
bytes and records current-source receipts. Production27370 actual0:
build117.812s/all8 actual-path strict180.125s, with trust0,
warningsAsError and autoImplicitfalse. ROOT receipt039a56 PASS including
all30282 standard-axiom entries. Production tree
7ebe54469e10cd208910b3a7d231754e16fe9873; results SHA256
d91229fe5949b0bde5229b00aac9e30e9a1f7a37bcfaf7f3e7d2fdfb7e66a7a3.
Only six evidence documents change after this actual completed gate.
One unchanged full gate is next; no C771 commit or push is claimed yet.

Reviewer receives [node queue](NODE_CLOSURE_QUEUE.md), this proof map,
the matching source SHA256 manifest/transport and verified commit receipt.
Reply with node, declaration, exact paper-premise or downstream-call
discrepancy. ROOT changes only supported node labels; reviewer-owned MAIN
blueprint/status files and external proof ownership are preserved.
