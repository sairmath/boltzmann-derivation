# C553: Actual general-cut incidence, ancestor paths and connected lines

Base: verified and pushed C552 `2e662b77a306b6273e03674fd20903ff58991bbe`.
Ten additive modules, 1708 source lines, 108 public declarations and four
private helpers. All 3679 preceding production sources are unchanged.

## Locked source and exact scope

Locked arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete relevant printed pages 25--27 and 64--73 were read, including
Definition 8.3, Definition 8.12(3), Figure 16 and (8.5)--(8.6).
The construction uses original maximal EDGE classes, whose atom sets can
overlap. Only bonds in affected classes are replaced. Untouched bonds,
inherited nonbond ends and empty ends retain their own original identity.

## Proved dependency removal

Independent local edge forms classify the constructed selected-chain bonds
and free/fixed ends. Exact finite fibers on literal original ports derive
their one/two-port counts and the bond's opposite bottom/top sides.
No successor, new edge arity, or target-incidence certificate is assumed.

Actual original ports are partitioned into untouched ports and the disjoint
sum of bond ports in affected maximal edge classes. The inverse recovers
the original edge's unique class, not a chosen atom partition. Affected
classes provide their own nonempty original atom list and local selection.
Inherited nonbond ends are always untouched, even inside an affected class.

The whole cut edge carrier is the sum of untouched original edges and the
independently constructed edges of affected classes. Explicit finite naming
produces a RawIncidence on the SAME original atom and port carriers, kinds,
sides and link count. The new port-edge map follows the proved source-port
partition. Every untouched edge retains its full original port fiber and
edge form; every replaced edge has exactly its local fiber.

Actual local selected-chain endpoints lie at strictly ordered original
atom indices. Joint original incidence converts this strict order into a
genuine nonempty original parent path. Each new global parent bond is
therefore either an untouched original single step or a proved original
ancestor chain through skipped atoms. Concatenation reflects every new
strict path into an original strict path and derives output acyclicity.
No false claim that a new skipping bond was an old single bond is used.

Original atom/side/old-line port uniqueness derives all required serial
pairing existence and uniqueness. Complete edge forms/fibers derive bond
orientation, nonempty-end arity and empty-end arity. These seven actual
construction properties feed the existing generic serial-component reline
constructor. The resulting actual connected lines satisfy full
LinePathWellFormed, rather than retaining potentially disconnected old
line-label fibers. Parent acyclicity and original top/bottom atom valence
are also retained literally by this relining.

## Frozen modules and declaration scope

- Definition812OrderedCutEdgeForm: independent local forms and exact fibers.
- Definition812OriginalCutArity: transport to literal original bond ports.
- Definition83AffectedSegmentPorts: true maximal-edge-class port partition.
- Cutting/OvSegmentAtomAncestor: indexed original incidence and ancestor order.
- Definition83GeneralCutRaw: actual global edge carrier, naming and incidence.
- Definition83GeneralCutSerial: derived original-port serial pairing.
- Definition83OriginalCutBondAncestor: actual local endpoints and original paths.
- Definition83GeneralCutArity: derived global orientation and end arities.
- Definition83GeneralCutParent: original-path reflection and output acyclicity.
- Definition83GeneralCutLinePath: constructed connected lines and valence.

The [ten-source manifest](OV_GENERAL_CUT_PATHS_C553_SHA256.txt) freezes each
source. Every explicit public declaration occurs once in both registries;
four private helpers are excluded. Counts: 3689 imports, 25003 blueprint
declarations and 22850 audit entries.

## Exact remaining obligations

This constructs the actual incidence and its complete oriented line paths,
not the full layered/linked output MoleculeData.WellFormed. Original endpoint
layers, root sentinels, empty-line lifetimes and original initial-link pairs
must next be transported to the constructed output. Full free/fixed
component classification and prescribed fixed assignments also remain.

NEW port incidence and ORIGINAL bond-to-nonfixed phase labels are distinct.
Do not equate them or drop inherited nonbond ends. The inherited
bottom-free/top-fixed O boundary still requires the precise local pair
normalization bridge to the opposite abstract convention. Native phase
measures, full original O factors, SAME Q, whole D, scalar radial/flux
factors, epsilon powers and free-outer/fixed-inner order must be preserved.
No full Proposition 8.14, unrestricted Delta, Sections 1--8 or Theorem 1
closure is asserted. External Alexander/BFK and Sections 12--15 ownership
remains unchanged.

## Verification

All ten prototypes ACTUALLY passed trust=0, warningAsError=true and
autoImplicit=false at default resources: forms/actualarity67855 firsttwo
16.982/16.247s; affectedports96571 first16.425s; originalancestor68226
first16.281s; globalraw5243 first16.36s; serial/originalnewbondancestor52340
firsttwo16.148/16.397s; globalarity/parent/linepath45994 all0 in
13.772/15.121/15.63s. Successful logs are empty. Failed earlier batches
stopped at separate unfinished files; they are not claimed successful.
Repairs expose definitionally equal carrier types, dependency projections,
and finite filter simplification; no statement, mathematical premise or
compiler resource was weakened.

Root read the full sources. Independent bounded mathematical/source reviews
covered all ten drafts and their exact representation boundaries.
Promotion changes only imports and cycle-specific namespace names.
Independent final production review PASSED for all ten sources; normalized
scratch/production comparisons are empty and exact hashes matched. The
independent count was reconciled to108public/four private helpers; no
declaration or registration was omitted.
Production build and all twelve actual-path strict checks ACTUALLY passed,
session58570 exit0: build118.122s and strict batch213.533s. Each invocation
used trust=0, warningAsError=true and autoImplicit=false at default resources.
Source/umbrella logs are empty; all108new declarations use no axioms beyond
propext, Classical.choice and Quot.sound, with no-axiom definitions recorded
explicitly. Exact source/registry/private-exclusion/command/log/compiler-
environment QA passed. All3679prior production sources remain unchanged.
Strict tree: `538def58e30dec199ae4b5c2ea827c8a1bb62a24`.
Manifest: `bd8b529d033ff8dd399b4ed6213c95e83ccac02b1df53276507a0474a3112d6e`.
Parent receipts: `71ac5c29e657f4b2e95d6b56e423b6efb500108cdf6d8db2d138d28dc2a4e4eb`.
Strict receipts: `20d6ce21308a6adcc225b3c4d5b086071c3bbe970310033b444f5348e3443d17`.
Environment: `ae152e1f3052ab6553198a267d1d4ac8e6f5ead6ff9932166ca44461f628fe77`.
Audit log: `9170750b12ec1f72118398c3589a3efbfdfd572ea821e89c677918f766d33c20`.
Actual-target regularity remains a separate obligation too; the legacy
abstract CutRegular result alone does not establish it on this endpoint-
exact carrier. Next ignored layer/link/regularity/phase drafts are not part
of this checkpoint and are not claimed verified here.
Final unchanged full gates remain required on the intended receipt-only
documentation delta. The existing absent Examples target is an explicit
script skip, not a compiled target. Final receipts belong in the commit
and following checkpoint record to avoid post-gate documentation changes.

C552 final unchanged full verification68777 ACTUALLY exited0 in95.825s;
log `856b706c54366ebdc639a4ffd2b41f893b0b6f76bda55df7d39d490257a9116c`;
receipts `2098b1e9b13af439f4f1a04a77d813528ec7a0fe2582b3d07cd7c3fdbe1eec2a`.
Safe main fast-forward, sairmath push and exact remote readback54051 exited0.
The protected main worktree edit was preserved; no completed gate is repeated.
