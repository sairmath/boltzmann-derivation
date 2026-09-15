# Section 11 worker status

## Scope, baseline, and interpretation

Local worktree: `/Users/alan/Documents/lean/Boltzmann/boltzmann-section11-toy`.
Branch: `milestone/section11-toy-algorithms`.
Base: `0bff1e4743fd2863175ad69bbc8b97fe1dc40a3d`.
The latest instruction is local only; no push or merge has been performed.

The locked source is arXiv:2408.07818v3, printed pages 99--123. The complete
locked section, its preceding cutting context, Proposition 10.4, and the
existing `Boltzmann/Molecule/Cutting/` foundations were read before the
implementation. PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

This branch proves the incidence-level cutting algorithms and their exact
counting statements under the explicitly displayed structural hypotheses.
It does **not** close Proposition 10.4 or certify the complete physical
Section 11 statement. The remaining source interfaces and the separate
Proposition 11.24 route obstruction are stated below.

Production changes are confined to new `Boltzmann/Molecule/Cutting/Toy*.lean`
modules. Integration changes are limited to `Boltzmann.lean`,
`blueprint/lean_decls`, `scripts/AxiomAudit.lean`, and this worker status file.
Definition73/Definition75, the Proposition 7.2 route, and Section 12 files
are not modified.

## Source coverage

All displayed counts use actual original atom, port, bond, line, component,
or chronological output identities. Cardinality equalities never supply an
unconstructed equivalence. Local degree or port assertions are proved
pointwise, not inferred from an aggregate identity.

| Source | Implementation and exact scope |
| --- | --- |
| Definitions 11.1--11.3 | `ToyBasic`: the original disjoint upper/lower carriers, directed cross-bond fibers, fixed `X`, two-connections, tree assumptions, and properness on the surviving carrier. The physical simplifications are separate interfaces below. |
| Definition 11.4 | `ToyMain`, `ToyGreedy`: actual priority rules and macro cuts, with the specified ordered pair/triple refinements. |
| Lemma 11.6 | `ToyForest`, `ToyComponentCount`: an actual boundary-to-component map, bijectivity on the affected components, and the exact single-port degree loss. The unaffected components of a forest are retained. |
| Proposition 11.7 | `ToyMainGain`: existence of a complete actual Model I run; all refined outputs elementary; exactly one `{4}`; at least `(|U|-1)/5` outputs of type `{33}`. The main counting theorem also covers every complete legal Model I run. |
| Lemma 11.8 | `ToyProper`: single-loss and greedy restoration invariants, finite restoration, and proper endpoint. |
| Definitions 11.9--11.10 | `ToyBasic`, `ToyUp`, `ToyDown`: Model I plus and the existing UP algorithm specialized to C-atoms; DOWN is the genuine reversal of the same incidence identities. |
| Proposition 11.12 | `ToyUp`, `ToyUpCount`, `ToyUpSigma`, `ToyUpCriterion`, `ToyDown`: termination, fixed-end monotonicity, elementary shapes, exact `{4}` count, and the zero-`{33}` tree/at-most-one-initial-degree-three criterion. |
| Definition 11.13; Proposition 11.14 | `ToyPlus*`: fixed-X selection priorities, actual complete runs, elementary output, `count4 <= comp(X)`, and `count33 >= (|X|-1)/5 - comp(X)`. Positive `rho` is explicit where needed. |
| Definition 11.15; Lemma 11.16 | `ToyModels`, `ToyComponents`, `ToyChildBound`, `ToyRelativeSelection`: Model II and an actual connected no-bottom selection with exactly two marked atoms, including the relative version on a current component. |
| Definition 11.17 | `ToyThreeComp*`: fixed selected-region sweep, degree-two cleanup, actual whole one-mark component removal, and finite repeated selection on the current surviving forest. |
| Proposition 11.19 | `ToyModelIIComplete`: an actual lower free-piece DOWN run followed by actual upper 3COMPUP; elementary nonempty outputs; exactly one `{4}`; at least `comp(X)/10` outputs of type `{33}`; every original atom occurs in exactly one output. This final API asserts existence of a complete legal execution. |
| Definitions 11.20--11.21; Proposition 11.22 | `ToyModels`, `ToyTwoConn*`: lower ancestor-focused DOWN with mandatory cross-pair priority, then upper UP. Every complete actual run is elementary, has exactly one `{4}` for positive `rho`, and has at least `twoConnections/2 >= c*|X|/2` outputs of type `{33}`. |
| Definition 11.23 | `ToyLayerSelection`, `ToyLayerConnections`: literal open/closed interval carriers, crossing lines, connected crossings, exceptional components, and maximum threshold selections with explicit constants and layer-bound dependence. Source boundary and threshold premises are visible. |
| Proposition 11.24 | `ToyLayerForest`, `ToyLayerIncidence`, `ToyLayerPaths`, `ToyLayerRoots`: upper forest, lower forest as the source layer premise, direction, exceptional-component estimates, and upper component count bounded by the upper crossing count. `ToyLayerBonds` proves the exact paired-bond count from actual entry/exit routes. Deriving those routes from the complete source hypotheses remains unresolved; see below. |

### Numbered equations

| Equations | Exact realization |
| --- | --- |
| (11.2) | `ToyMainGain`: actual Model I refinement count and the factor `1/5`. |
| (11.3) | `ToyMainCount`, `ToyMainGain`: chronological pair/greedy/four-event accounting. |
| (11.4) | `ToyBoundaryCount`, `ToyMainPotential`: the actual lower boundary/component potential and its telescoping changes. |
| (11.5) | `ToyModelIPlus`: `comp(X) <= delta * |X|` with the ratio parameter supplied explicitly. |
| (11.6)--(11.7) | `ToyPlusGain`, `ToyPlusFour`, `ToyPlusPotential`: the exact component error and stronger `count4 + splitCount <= comp(X)` bound, using actual cut markers. |
| (11.8) | `ToyModelII`: the original `X`, its cardinality lower bound, and the explicit component-ratio inequality. |
| (11.9) | `toy_proposition1119`: exact `1/10` gain on the concatenated lower/upper chronological output list. |
| (11.10) | `toyComponentPotential` in `ToyComponents`: the displayed `1/5` and `1/10` component potential on each actual surviving carrier. |
| (11.11) | `ToyThreeCompLoopGain`, `ToyThreeCompPotentialForestGain`: the drop through an actual complete loop is paid for by that loop's actual `{33}` outputs. |
| (11.12) | `ToyThreeCompEquation`: the exact maximum, including `max(1,(lambda-6)/2)`, from conservation of original atoms in the actual cuts. |
| (11.13)--(11.14) | `ToyThreeCompPotentialCount`, `ToyThreeCompPotentialForest*`: actual retained-component carriers, exact boundary maps, and the marked-component inequality; untouched forest components cancel using an explicit carrier identity. |
| (11.15) | `ToyThreeCompPotentialCount`, `ToyThreeCompPotentialForestGain`: the exact numerical comparison and potential bound, with all coefficients retained. |
| (11.16) | `ToyModelIII`: the original two-connection fiber count and its explicit `c` lower bound. |
| (11.17) | `ToyTwoConnCount`, `ToyTwoConnGain`, `ToyTwoConnResult`: chronological witnesses for every original two-connection, charged at most twice to each actual lower `{33}` output. |
| (11.18)--(11.20) | `ToyLayerSelection`: the actual maximum candidates, threshold inequalities, successor layer, and dependence on both constants and the layer bound. Informal asymptotic comparisons are explicit inequalities; no universal constant is invented. |

Administrative transitions are recorded with an empty cut. Output elementarity
is stated for nonempty cuts; empty cuts satisfy none of the counted elementary
shapes. Model II uses a typed sum to retain its two different raw state carriers,
in the order `lower.map inl ++ upper.map inr`.

### Nested macro cuts and the actual free-piece carrier

`ToyRefinementPiece`, `ToyRefinementNested`, `ToyRefinementDegree`,
`ToyRefinementEntries`, and `ToyRefinementCounts` close the separate semantic
transport for Model I/I-plus pair and triple macros. They reuse the original
free-piece atom/port/edge identities, preserve already fixed ends of the
current state, and retain free ends created at the macro boundary. After each
internal cut, every retained original port has exactly the same form as in
the corresponding ambient ordered refinement.

The proofs transport port fibers, individual degrees, fixed-side conditions,
actual bond incidence, and all five elementary shape predicates. They then
identify the chronological output lists position by position, prove the
actual internal survivor set is empty, and transfer the `{4}`/`{33}` counters
to the existing macro event counts. No shape assertion is deduced from a
total-degree identity. A global line-path certificate for an arbitrary
disconnected raw free piece is not asserted; the nested-cut equality uses
the existing port-local Cut semantics.

## Remaining source interfaces and exact obstacles

### Proposition 10.4 is still conditional

`NoTwoOvSegments` remains an explicit input wherever required. No declaration
proves Proposition 10.4, discards parallel bonds without that input, or turns
a source structural assumption into an unconditional theorem. Other displayed
inputs include line-path well-formedness, parent acyclicity, two top and two
bottom ports, the C-molecule condition, full/free initial ends, and the
appropriate literal tree/forest and layer conditions.

### Physical simplifications and the original rho

The generic toy predicates encode the combinatorial part of Definition 11.1. They do
not encode the phase-space support condition making every `{33}` piece good
in Definition 9.4, or identify the original initial-cumulant `H0` carrier.
The corresponding attachment from physical F-membership is not proved here.
Consequently a `{33}` count here is a count of that elementary shape, not a
new assertion of an analytic gain under unstated support conditions.

For the generic layer-selection theorems, the source comparison of its global
`rho` with layer crossings, and the bottom
identity `v*_1 = s_(ellU-1)` from Proposition 10.4(9) and `H0 = empty`, must be
supplied through the exact displayed boundary/threshold interfaces. The local
finite maximum arguments prove their consequences without claiming those
upstream source attachments. Positive `rho` in Model I plus/III records the
source's `rho >> 1`; the empty-crossing case does not give a unique `{4}`.

### Proposition 11.24: actual bonds versus crossing particle lines

The exact remaining route input is the `hroutes` argument of
`toyPairedCrossBonds_count_of_entry_routes` in `ToyLayerBonds`. For every actual
line counted by `v*`, it requires an actual upper-to-lower entry bond whose
origin is that line or its middle component, and an edge-avoiding continuation
from its lower endpoint to an upper atom inside the selected carrier. From
these paths the proof constructs a distinct exit, the path entirely within
the lower carrier, and an injection into actual paired crossing bonds.

The original Definition 3.20 clause B has been used in full to discharge the
root coverage and upper component bounds. It permits an incoming line to pass
through the upper layer without an upper atom and remain an upper root line.
The proved estimate for counted lines with no upper atom is `<= s_upper`;
smallness of `s_upper` does not prove that this set is empty. Such a line does
not itself supply the entry bond needed by the exact `>= rho''` conclusion.

This is a remaining local route obligation relative to the full paper
hypotheses, not an assumption relabeled as a completed Proposition 11.24.
The exact count has not been silently weakened or replaced by a count of
particle lines. The diagnostic modules document which finite interfaces have
been checked; they do not assert a counterexample to the complete physical
paper proposition.

The parameterized `ToyLayerChain*` diagnostic uses actual `MoleculeData`
well-formedness, original Clause B and Clause D at every layer, C-atoms,
fullness, `NoTwoOvSegments`, and literal per-layer multigraph forests. It
also proves that the existing canonical `initialLinkLabelSet` is empty.
This is a checked finite initial-link support statement, separate from a
full physical F-membership or goodness certificate. The family
computes the existing Definition 7.1 quantity as `rho = n+6`, the lower
crossing and connection counts as `rho' = rho'' = n+3`, the upper crossing
count as `3`, and the actual cross-bond count as `n+1`. For `n >= 2`, `C >= 2`,
`C' >= 1`, and `3*C^2 < n+6`, both maximum candidate sets are the bottom
singleton, so the selected layers are
exactly 1 and 2. There are no middle exceptional components, yet the paired
bond count is strictly below `rho''`.

The separation premises are nonvacuous at arbitrarily large scales: for
natural `K` and `C' >= 1`, take `C = K*(C')^2+2` and `n = 3*C^2`. Thus finite
root clauses and quantitative separation alone do not discharge `hroutes`.
Any completion from the full physical hypotheses must supply a further
source consequence excluding the exhibited obstruction, or resolve the
source interpretation of the exact crossing-line/bond count. No such extra
condition is installed as an unqualified theorem in this branch.

## Verification and commit records

`bash scripts/verify.sh` passed all ten stages with exit code 0 at commit
`7ab6a389c9e1a64f07cb57de330ce22dd8cd5abe`:

- Full build: 10,315 jobs completed successfully.
- Umbrella: 1,659 modules; import DAG: 3,370 internal edges.
- Trust scan: 1,660 Lean files passed.
- Axiom audit: 13,120 declarations passed; only `Classical.choice`,
  `Quot.sound`, and `propext` were used.
- Documentation: 20 files and 124 local links passed.
- Blueprint registry: 15,273 declarations passed.
- Explicit examples compilation and generated/dependency-file cleanliness passed.

All 113 final production source hashes match successful executions of
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`.
`production-strict-manifest.json` lists every source hash, exact flags, and
its successful compilation log. The first sequential strict pass was
interrupted after 75 successful files when a concurrent Lake dependency
rebuild temporarily removed an imported object. The affected file and all
remaining files were checked successfully after that build finished; both
original and retry logs are retained.

The final status-only edit records these results after the full script. Its
English/documentation links, registry consistency, source-hash coverage,
allowed file scope, and working-tree state are checked separately. Production
sources and registry contents retain the hashes verified by the full script.

Local artifacts are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification`.
`commits.txt` contains the full final commit sequence, `sources.txt` the
source list and hashes, and `public-declarations.txt` the 1,068 public names.
`SHA256SUMS.txt` includes every delivered log and inventory.

| Verification artifact | SHA256 |
| --- | --- |
| `full-verify.log` | `1b9feba29c8b6bcdb79aa39090b2a1350aceb6839df12848aa8ac91171f46dd6` |
| `production-strict-manifest.json` | `a1927360a6c5006ec11941a18b66872b67cad2422a2f40039214f0d4eca7182a` |
| `stable-production-strict.log` | `71e6850671573267d3b2fe313301fc804f01eb9fafdae842aa8f6080195f6914` |
| `stable-production-strict-remainder.log` | `12e4ef59b86dfef7d8d18dadfd21887ba28540fd58ff2e0bee25352e359032fa` |
| `chain-structure-strict.log` | `e7b64a357f7263595314e086d44bbd96519ffa8c3cc26e14d4ddc0aac8d46f0c` |
| `section11-chain-numerics-validation.log` | `2bdb581d8650bd7d0f909906f229c04d6d33958232440919625867853da2a05a` |
| `ToyRefinementPiece.strict.log` | `7b17ea41d2bf534507ce58afba1ae78c88d7fed006ad3291f156c26f37b1b138` |
| `ToyRefinementNested.strict.log` | `e4f7095ff8f7c086ecbc40bafffb25ad76c7cffaa49f41e177d7a6d6c2ae520a` |
| `ToyRefinementEntries.strict.log` | `f6a9eb89f0f4eeea6f3e623f84114cc638b29454e9c4f9d35fca97dfeae21729` |
| `ToyRefinementCounts.strict.log` | `ec8b5800d942a084c4e46cf48f05b50dbeb191475390067ebff61ad40a6899e9` |
| `section11-refinement-degree-verify.log` | `4f00f5287ce029cb661d494600c002bc3069b915e537b79ef6288ec8237538ee` |
| `section11-source-audit.md` | `26dee208cfdc2af70eade27aea75824670f1f111760478ec01bec0858b953c95` |

### Commit sequence through verified integration

The final status-only commit is additionally recorded in the delivered `commits.txt`.

| Commit | Change |
| --- | --- |
| `88782f1` | Add toy model incidence carriers, UP runs, and no-bottom selection |
| `df77e6f` | Add connected-cut boundary proof and exact toy main operation order |
| `4ddfcbd` | Construct layer selection, component counting maps, and two-connection runs |
| `172dee4` | Prove toy UP sigma conservation and complete thirty-three criterion |
| `1fe1c34` | Prove greedy restoration, localized three-component sweeps, and DOWN transport |
| `4d249dd` | Derive exact forest potential changes, closure runs, and layer path bounds |
| `312b495` | Complete Proposition 11.7 with actual runs, elementary outputs, and exact counting |
| `d61c9e5` | Complete Model III with actual two-child counting and unique degree-four output |
| `daa9cfc` | Prove equation 11.12 by conservation of actual original-atom cuts |
| `3645e61` | Complete Model I plus with exact component error and finite actual runs |
| `7488b39` | Prove retained-component potential bounds and relative two-mark selection |
| `fe0d43a` | Derive layer root paths from exact source clauses and document remaining interfaces |
| `33f9280` | Prove whole-component cleanup and exact forest loop potential estimates |
| `c1926c9` | Construct free-piece DOWN and complete upper forest iteration for Model II |
| `3b16844` | Complete Model II with ordered actual phases and exact original-atom partition |
| `fa56a3a` | Verify actual layer counts and expose the precise paired-bond route obstruction |
| `db0dda6` | Prove nested free-macro refinement semantics and exact output count transport |
| `7ab6a38` | Register toy modules and public declarations with independent Section 11 status |

## Source and explicit public declaration inventory

The 113 production modules below declare 1068 explicit public Lean names. Each name is present in both `blueprint/lean_decls` and `scripts/AxiomAudit.lean`. Private implementation helpers, generated recursors, and generated structure projections are not additional explicit source declarations.

### ToyBasic.lean

[Source](../Boltzmann/Molecule/Cutting/ToyBasic.lean) | SHA256: `51b1ee568c87ec79a2b71b66e4ef3349903b1ab9e7f5bf754b670a60f5e55ba4`

```text
Boltzmann.Molecule.RawIncidence.toyCrossBonds
Boltzmann.Molecule.RawIncidence.mem_toyCrossBonds
Boltzmann.Molecule.RawIncidence.toyCrossAt
Boltzmann.Molecule.RawIncidence.mem_toyCrossAt
Boltzmann.Molecule.RawIncidence.toyX
Boltzmann.Molecule.RawIncidence.mem_toyX
Boltzmann.Molecule.RawIncidence.toyTwoConnections
Boltzmann.Molecule.RawIncidence.toyTwoConnections_subset_toyX
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure
Boltzmann.Molecule.RawIncidence.ToyModelI
Boltzmann.Molecule.RawIncidence.ToyAtMostOneCross
Boltzmann.Molecule.RawIncidence.ToyModelIPlus
Boltzmann.Molecule.RawIncidence.ToyProper
Boltzmann.Molecule.RawIncidence.toy_bond_eq_of_endpoints
Boltzmann.Molecule.RawIncidence.ToyModelI.toyX_eq
Boltzmann.Molecule.RawIncidence.toy_cross_parent_injective
Boltzmann.Molecule.RawIncidence.toy_cross_card_eq_X_card
```

### ToyBoundaryCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyBoundaryCount.lean) | SHA256: `d8e27ab12a725911d83861ddde7c892ac5c57fe5f987647f9f3a4c273654997a`

```text
Boltzmann.Molecule.RawIncidence.toy_lower_degreeThree_set_after_cut
Boltzmann.Molecule.RawIncidence.toy_lower_degreeThree_card_after_cut
Boltzmann.Molecule.RawIncidence.toyLowerPotential
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_connected_cut
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_single_change
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.removed_degreeThree_card
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.boundary_degree_four
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_cut
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.lowerPotential_drop_one
Boltzmann.Molecule.RawIncidence.ToyGreedyRun.lowerPotential
Boltzmann.Molecule.RawIncidence.ToyProper.lowerPotential_erase_three
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_erase_external
```

### ToyChildBound.lean

[Source](../Boltzmann/Molecule/Cutting/ToyChildBound.lean) | SHA256: `91d965938822886f77a11fd6663133ac5396d9bdb229d088ca59bbaca603e608`

```text
Boltzmann.Molecule.RawIncidence.toy_child_live_bottom_port
Boltzmann.Molecule.RawIncidence.toy_child_card_add_two_le_degree_at
Boltzmann.Molecule.RawIncidence.toy_child_card_add_two_le_degree
Boltzmann.Molecule.RawIncidence.toy_child_mark_card_le_two
Boltzmann.Molecule.RawIncidence.toy_lemma1116
```

### ToyComponentCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponentCarriers.lean) | SHA256: `2d17c25eff05bb6b556f6261fc22e17d0d528e38e87d13bb18206643eb249cb2`

```text
Boltzmann.Molecule.RawIncidence.toy_sameBondComponent_closed_membership
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_restrict_closed
```

### ToyComponentCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponentCount.lean) | SHA256: `019442153feb39fac7ce4c3335fe26d9abc7aa98724735d9386d85064f8d30e2`

```text
Boltzmann.Molecule.RawIncidence.toy_last_boundary_on_path
Boltzmann.Molecule.RawIncidence.toyBoundaryComponent_surjective
Boltzmann.Molecule.RawIncidence.toyBoundaryAllComponentsEquiv
Boltzmann.Molecule.RawIncidence.toy_componentNumber_sdiff_eq_boundary_card
Boltzmann.Molecule.RawIncidence.toy_atomBondComponent_eq_of_preconnected
Boltzmann.Molecule.RawIncidence.toy_bondComponentNumber_eq_one
Boltzmann.Molecule.RawIncidence.toy_component_difference_after_connected_cut
Boltzmann.Molecule.RawIncidence.toy_sameBondComponent_restrict_closed
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms
Boltzmann.Molecule.RawIncidence.mem_toySelectedComponentAtoms
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_subset
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_closed
Boltzmann.Molecule.RawIncidence.toySelectedComponentMap
Boltzmann.Molecule.RawIncidence.toySelectedComponentMap_injective
Boltzmann.Molecule.RawIncidence.toySelectedComponentMap_surjective
Boltzmann.Molecule.RawIncidence.toy_componentNumber_selected_eq
Boltzmann.Molecule.RawIncidence.toy_component_difference_retaining_components
```

### ToyComponentMerge.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponentMerge.lean) | SHA256: `eac0d87ad5e4ee0b3e7433f598b5e8761294c5430b8b784dca9251f8c90f7880`

```text
Boltzmann.Molecule.RawIncidence.toyTouchingComponents
Boltzmann.Molecule.RawIncidence.toyInsertComponentMap
Boltzmann.Molecule.RawIncidence.toy_untouched_component_closed
Boltzmann.Molecule.RawIncidence.toyInsertComponentMap_ne_inserted
Boltzmann.Molecule.RawIncidence.toyInsertComponentMap_injOn_untouched
Boltzmann.Molecule.RawIncidence.toyTouchingComponents_card_le
Boltzmann.Molecule.RawIncidence.toy_componentNumber_insert_bound
Boltzmann.Molecule.RawIncidence.toy_componentNumber_insert_drop_le_two
Boltzmann.Molecule.RawIncidence.toy_seesAtom_unique
Boltzmann.Molecule.RawIncidence.toy_neighbor_nonFixed_port
Boltzmann.Molecule.RawIncidence.toy_neighbor_card_le_degreeIn
Boltzmann.Molecule.RawIncidence.toy_degreeThree_insertion_component_drop
```

### ToyComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponents.lean) | SHA256: `d34c74c880520867de53f46187140e268b9a6885f767ef0974ff9342b1751ee9`

```text
Boltzmann.Molecule.RawIncidence.ToyNoBottom
Boltzmann.Molecule.RawIncidence.toyDegreeThreeAtoms
Boltzmann.Molecule.RawIncidence.mem_toyDegreeThreeAtoms
Boltzmann.Molecule.RawIncidence.toyComponentPotential
Boltzmann.Molecule.RawIncidence.ToyNoBottom.mem_of_descendant
Boltzmann.Molecule.RawIncidence.toyNoBottom_descendantsOf
Boltzmann.Molecule.RawIncidence.ToyNoBottom.union
Boltzmann.Molecule.RawIncidence.toy_sameBondComponent_mono
Boltzmann.Molecule.RawIncidence.ToyNoBottom.sameBondComponent_of_descendant
Boltzmann.Molecule.RawIncidence.toy_descendantsOf_preconnected
Boltzmann.Molecule.RawIncidence.toy_union_preconnected_of_bond
Boltzmann.Molecule.RawIncidence.toy_exists_boundary
Boltzmann.Molecule.RawIncidence.toyChildren
Boltzmann.Molecule.RawIncidence.mem_toyChildren
Boltzmann.Molecule.RawIncidence.toy_descendantsOf_eq_insert_biUnion
Boltzmann.Molecule.RawIncidence.toy_exists_two_marked_descendants
Boltzmann.Molecule.RawIncidence.toy_exists_two_marked_noBottom_of_small_descendants
Boltzmann.Molecule.RawIncidence.toy_exists_two_marked_noBottom
```

### ToyCrossBounds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCrossBounds.lean) | SHA256: `0ef40f1dc101973751d4bcbdf225f7132126e0728fdb5571522af7e8402e2fac`

```text
Boltzmann.Molecule.RawIncidence.toy_bond_topPort_injective
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_child_mem
Boltzmann.Molecule.RawIncidence.toy_brokenCross_lower_capacity
Boltzmann.Molecule.RawIncidence.toy_bondEdge_of_adjacent
Boltzmann.Molecule.RawIncidence.toy_greedyPair_cross_bound
Boltzmann.Molecule.RawIncidence.toy_greedyTriple_cross_bound
Boltzmann.Molecule.RawIncidence.toy_upperSingle_cross_le_one
Boltzmann.Molecule.RawIncidence.toy_upperSingle_cross_eq_one
Boltzmann.Molecule.RawIncidence.toy_cross_pair_break_eq_lower
Boltzmann.Molecule.RawIncidence.toy_crossPair_cross_le_two
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_eq_empty_of_upper_empty
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_eq_empty_of_upper_empty
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_empty_cut
Boltzmann.Molecule.RawIncidence.toy_upperSingle_cross_eq_zero_of_no_neighbor
```

### ToyCrossCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCrossCount.lean) | SHA256: `c303e4062bc01325c6c5f79458e01b4ee093c597d162ed6cee2ebbaf107fb74d`

```text
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds
Boltzmann.Molecule.RawIncidence.mem_toyLiveCrossBonds
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds
Boltzmann.Molecule.RawIncidence.mem_toyBrokenCrossBonds
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_mono
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_univ
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_empty
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_card
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_first_break
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_count
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_first_break_complete
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_count_complete
```

### ToyCrossEffects.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCrossEffects.lean) | SHA256: `76ae00aabfdf65c8f3628dde464e9e9d6208b0a94956f5d47a44d0786706a171`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_of_upper_lower_adjacent
Boltzmann.Molecule.RawIncidence.toy_crossAt_witness_of_adjacent
Boltzmann.Molecule.RawIncidence.ToyAtMostOneCross.lower_neighbor_unique
Boltzmann.Molecule.RawIncidence.toy_no_lower_neighbor_of_not_mem_X
Boltzmann.Molecule.RawIncidence.ToyNearProper.congr_state
Boltzmann.Molecule.RawIncidence.ToyProper.nearProper_refl
Boltzmann.Molecule.RawIncidence.ToyProper.erase_external_without_neighbor
Boltzmann.Molecule.RawIncidence.toy_lower_degree_cross_pair
Boltzmann.Molecule.RawIncidence.ToyProper.cut_cross_pair
```

### ToyDown.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDown.lean) | SHA256: `c4a59a2497948b42f996a8fa22ba00140f89b37dad0703f133c22136583d8e28`

```text
Boltzmann.Molecule.RawIncidence.ToyDownStep
Boltzmann.Molecule.RawIncidence.ToyDownRun
Boltzmann.Molecule.RawIncidence.toyDown_mem_focus
Boltzmann.Molecule.RawIncidence.toyDown_degreeTwo_step
Boltzmann.Molecule.RawIncidence.toyDown_chooseDegreeThree_step
Boltzmann.Molecule.RawIncidence.toyDown_exists_complete_run
Boltzmann.Molecule.RawIncidence.toyDown_count_congr
Boltzmann.Molecule.RawIncidence.toyDown_mono_and_elementary
Boltzmann.Molecule.RawIncidence.toyDown_four_count
Boltzmann.Molecule.RawIncidence.toyDown_countThirtyThree_zero_iff
Boltzmann.Molecule.RawIncidence.toyDown_thirtyThree_pos_of_cycle_or_two_degreeThree
Boltzmann.Molecule.RawIncidence.toyDown_tree_outputs_three_or_four
```

### ToyDownIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDownIncidence.lean) | SHA256: `a0d0bb46c7843c143465f6fe79ab240a62ddec635e9d8b3e8e3137679a300e2b`

```text
Boltzmann.Molecule.Side.toyReverse
Boltzmann.Molecule.Side.toyReverse_twice
Boltzmann.Molecule.Side.toyReverse_eq_bottom
Boltzmann.Molecule.Side.toyReverse_eq_top
Boltzmann.Molecule.RawIncidence.toyReverse
Boltzmann.Molecule.RawIncidence.toyReverse_twice
Boltzmann.Molecule.RawIncidence.toyReverse_edgeAtAtomOnSide
Boltzmann.Molecule.RawIncidence.toyReverse_parentVia
Boltzmann.Molecule.RawIncidence.toyReverse_parent
Boltzmann.Molecule.RawIncidence.toyReverse_serialAt
Boltzmann.Molecule.RawIncidence.LineTraversal.toyLastAtom
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend_edges
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend_atoms
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend_lastAtom
Boltzmann.Molecule.RawIncidence.LineTraversal.toyReverseData
Boltzmann.Molecule.RawIncidence.toyReverse_portsOfEdgeOnSide
Boltzmann.Molecule.RawIncidence.toyReverse_endEdgesOnSide
Boltzmann.Molecule.RawIncidence.toyReverse_bottomEndEdges
Boltzmann.Molecule.RawIncidence.toyReverse_topEndEdges
Boltzmann.Molecule.RawIncidence.toyReverse_bottomEndsOfLine
Boltzmann.Molecule.RawIncidence.toyReverse_topEndsOfLine
Boltzmann.Molecule.RawIncidence.toyReverse_bondOrientation
Boltzmann.Molecule.RawIncidence.toyReverse_lineEnds
Boltzmann.Molecule.RawIncidence.toyReverse_bottomEndOf
Boltzmann.Molecule.RawIncidence.toyReverse_topEndOf
Boltzmann.Molecule.RawIncidence.toyReverse_linePath
```

### ToyDownTransport.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDownTransport.lean) | SHA256: `84d3a401c622b5115b202e545e7a50cb1f37036e4d99bcb4657c4aba89aff698`

```text
Boltzmann.Molecule.RawIncidence.toyReverse_oSerialNext
Boltzmann.Molecule.RawIncidence.toyReverse_oSerialChain
Boltzmann.Molecule.RawIncidence.toyReverse_sameMaximalOvSegment
Boltzmann.Molecule.RawIncidence.toyReverse_segmentAtoms
Boltzmann.Molecule.RawIncidence.toyReverse_segmentIntact
Boltzmann.Molecule.RawIncidence.toyReverse_seesAtom
Boltzmann.Molecule.RawIncidence.toyReverse_precedes
Boltzmann.Molecule.RawIncidence.toyReverse_parentAcyclic
Boltzmann.Molecule.RawIncidence.toyReverse_isLowestIn
Boltzmann.Molecule.RawIncidence.toyReverse_isHighestIn
Boltzmann.Molecule.RawIncidence.toyReverse_portForm
Boltzmann.Molecule.RawIncidence.toyReverse_degreeIn
Boltzmann.Molecule.RawIncidence.toyReverse_piecePortForm
Boltzmann.Molecule.RawIncidence.toyReverse_pieceDegree
Boltzmann.Molecule.RawIncidence.toyReverse_fixedPiecePortsAt
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsTwoAt
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsTwo
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsThree
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsFour
Boltzmann.Molecule.RawIncidence.toyReverse_pieceBondBetween
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsThirtyThree
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsThirtyThreeA
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsFortyFour
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsElementary
Boltzmann.Molecule.RawIncidence.toyReverse_noTwoOvSegments
Boltzmann.Molecule.RawIncidence.toyReverse_twoTopPorts
Boltzmann.Molecule.RawIncidence.toyReverse_twoBottomPorts
Boltzmann.Molecule.RawIncidence.toyReverse_noCTopFixedEnd
Boltzmann.Molecule.RawIncidence.toyReverse_ovParent
Boltzmann.Molecule.RawIncidence.toyReverse_ovAdjacent
Boltzmann.Molecule.RawIncidence.toyReverse_isOvConnected
Boltzmann.Molecule.RawIncidence.toyReverse_bondSimpleGraph
Boltzmann.Molecule.RawIncidence.toyReverse_initialThreeAtoms
Boltzmann.Molecule.RawIncidence.toyReverse_noCBottomFixedEndIn
Boltzmann.Molecule.RawIncidence.toyReverse_noCTopFixedEndIn
```

### ToyForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyForest.lean) | SHA256: `b9249f3e0681eba0fb5de1b5f4e0cafb7073e811dda2328e32fdf864280a3ec8`

```text
Boltzmann.Molecule.RawIncidence.toy_forest_boundary_endpoints_unique
Boltzmann.Molecule.RawIncidence.toyBoundaryAtoms
Boltzmann.Molecule.RawIncidence.toyBoundaryComponent
Boltzmann.Molecule.RawIncidence.toyBoundaryComponent_injective
Boltzmann.Molecule.RawIncidence.toyBoundaryComponentEquiv
Boltzmann.Molecule.RawIncidence.toy_boundary_newlyFixed_nonempty
Boltzmann.Molecule.RawIncidence.toy_newlyFixed_cut_neighbor
Boltzmann.Molecule.RawIncidence.toy_boundary_newlyFixed_card_eq_one
Boltzmann.Molecule.RawIncidence.toy_boundary_degree_drop_one
```

### ToyForestCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyForestCount.lean) | SHA256: `5c19037b4b277f093468a19943c2b04d6f91b589f0bfc6d22063642edd91ba9c`

```text
Boltzmann.Molecule.RawIncidence.toyComplementComponentMap
Boltzmann.Molecule.RawIncidence.toy_cut_atomComponent_eq
Boltzmann.Molecule.RawIncidence.toy_boundary_original_component
Boltzmann.Molecule.RawIncidence.toy_exists_boundary_of_original_component
Boltzmann.Molecule.RawIncidence.toy_affected_component_iff
Boltzmann.Molecule.RawIncidence.toy_untouched_component_subset_complement
Boltzmann.Molecule.RawIncidence.toyComplementComponentMap_injOn_untouched
Boltzmann.Molecule.RawIncidence.toyComplementComponentMap_surjective_untouched
Boltzmann.Molecule.RawIncidence.toy_forest_component_difference
```

### ToyFreePiece.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePiece.lean) | SHA256: `4de5e272c2d934e4698209022fea633d5553447da9021ab1663fd1e060ad12ac`

```text
Boltzmann.Molecule.toyIdentityEnumeration
Boltzmann.Molecule.RawIncidence.toyFreePiecePorts
Boltzmann.Molecule.RawIncidence.mem_toyFreePiecePorts
Boltzmann.Molecule.RawIncidence.toyFreePieceEdges
Boltzmann.Molecule.RawIncidence.mem_toyFreePieceEdges
Boltzmann.Molecule.RawIncidence.toyFreePieceLines
Boltzmann.Molecule.RawIncidence.mem_toyFreePieceLines
Boltzmann.Molecule.RawIncidence.toyFreePiece
Boltzmann.Molecule.RawIncidence.toyFreeAtomEquiv
Boltzmann.Molecule.RawIncidence.toyFreePortEquiv
Boltzmann.Molecule.RawIncidence.toyFreeEdgeEquiv
Boltzmann.Molecule.RawIncidence.toyFreeLineEquiv
Boltzmann.Molecule.RawIncidence.toyFreePiece_atomKind
Boltzmann.Molecule.RawIncidence.toyFreePiece_portAtom
Boltzmann.Molecule.RawIncidence.toyFreePiece_portEdge
Boltzmann.Molecule.RawIncidence.toyFreePiece_portSide
Boltzmann.Molecule.RawIncidence.toyFreePiece_lineOfEdge
Boltzmann.Molecule.RawIncidence.toyFreePiece_edgeForm
Boltzmann.Molecule.RawIncidence.toyFreePiece_isCMolecule
```

### ToyFreePieceForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceForms.lean) | SHA256: `3cbd605649d15e4685ac4a72fb48a2fa13e4313f71dd3c9e7d7ae7e858c3e929`

```text
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_iff_ports
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_of_opposite_ports
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_of_seesAtom
Boltzmann.Molecule.RawIncidence.toy_piecePortForm_univ
Boltzmann.Molecule.RawIncidence.toyFreePiece_edgeForm_eq_piecePortForm
Boltzmann.Molecule.RawIncidence.toyFreePiece_initial_degree
```

### ToyFreePieceGraph.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceGraph.lean) | SHA256: `593f529b9a54ae2fc14d50515235e98829d8734afa31d856e28eb7e6599272ba`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_graphAtomEquiv
Boltzmann.Molecule.RawIncidence.toyFreePiece_bondGraphIso
Boltzmann.Molecule.RawIncidence.toyFreePiece_isTree
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.lower_noBottom
```

### ToyFreePieceIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceIncidence.lean) | SHA256: `4ace3e0c144805f13474d082ec417b22b8d8ad07ede06c4e7c5390591607442a`

```text
Boltzmann.Molecule.RawIncidence.toyFreeAtom_injective
Boltzmann.Molecule.RawIncidence.toyFreePort_injective
Boltzmann.Molecule.RawIncidence.toyFreeEdge_injective
Boltzmann.Molecule.RawIncidence.toyFreeLine_injective
Boltzmann.Molecule.RawIncidence.toyFreePiece_edgeAtAtomOnSide
Boltzmann.Molecule.RawIncidence.toyFreePiece_serialAt
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_of_parentVia
Boltzmann.Molecule.RawIncidence.toyFreePiece_parentVia
Boltzmann.Molecule.RawIncidence.toyFreePiece_parent
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsAtAtomOnSide_image
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsAtAtomOnSide_card
Boltzmann.Molecule.RawIncidence.toyFreePiece_twoTopPorts
Boltzmann.Molecule.RawIncidence.toyFreePiece_twoBottomPorts
Boltzmann.Molecule.RawIncidence.toyFreePiece_isFull
```

### ToyFreePiecePath.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePiecePath.lean) | SHA256: `e67dd20ff4df74da28f3a4c266a8f6d18c58636c5e44a01c51a865423468496c`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_linePath
```

### ToyFreePieceStructure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceStructure.lean) | SHA256: `7d119a22507cc8c35cfd096dc8ce43ac8f9d960b76dbf49b4462f741d9c44c94`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsOfEdge_image
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsOfEdge_card
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsOfEdgeOnSide_image
Boltzmann.Molecule.RawIncidence.toyFreePiece_bondOrientation
Boltzmann.Molecule.RawIncidence.toyFreePiece_no_emptyEnd
Boltzmann.Molecule.RawIncidence.toyFreePiece_emptyEndArity
Boltzmann.Molecule.RawIncidence.toyFreePiece_nonemptyEndArity
Boltzmann.Molecule.RawIncidence.toyFreePiece_parentAcyclic
Boltzmann.Molecule.RawIncidence.toyFreePiece_mem_segmentAtoms
Boltzmann.Molecule.RawIncidence.toyFreePiece_noTwoOvSegments
```

### ToyFreePieceTraversal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceTraversal.lean) | SHA256: `611c72329d02f8783613697029cca1ec224596a28d2ee604947d83a6dbc362b4`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_end_of_incidence
Boltzmann.Molecule.RawIncidence.toyFreePiece_not_bond
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_mem_start_of_mem_lowerClosed
Boltzmann.Molecule.RawIncidence.toyFreePiece_traversal
```

### ToyGreedy.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGreedy.lean) | SHA256: `03d66e880d2b181a732cfc26b10406695f564f647f7900d8907466080bcae91a`

```text
Boltzmann.Molecule.RawIncidence.ToyGreedyPair
Boltzmann.Molecule.RawIncidence.ToyGreedyTriple
Boltzmann.Molecule.RawIncidence.ToyGreedyAction
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.atoms
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.refinement
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.card_remaining_lt
Boltzmann.Molecule.RawIncidence.toy_pieceBondBetween_of_adjacent
Boltzmann.Molecule.RawIncidence.toy_pieceIsThirtyThree_of_adjacent
Boltzmann.Molecule.RawIncidence.toy_greedyPair_shape
Boltzmann.Molecule.RawIncidence.toy_adjacent_degree_erase
Boltzmann.Molecule.RawIncidence.toy_greedyTriple_endpoints_not_adjacent
Boltzmann.Molecule.RawIncidence.toy_degree_erase_of_not_adjacent
Boltzmann.Molecule.RawIncidence.toy_greedyTriple_refinement_shape
```

### ToyLayerBonds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBonds.lean) | SHA256: `ce37cad0535ef21418c6a1446447eb78d3e0c4524ede903e044ce610a591bbe5`

```text
Boltzmann.Molecule.RawIncidence.toy_exit_bond_of_avoiding_walk
Boltzmann.Molecule.RawIncidence.toy_paired_bond_of_avoiding_walk
Boltzmann.Molecule.LayerData.ToyEntryFromCrossing
Boltzmann.Molecule.LayerData.toyEntryFromCrossing_unique
Boltzmann.Molecule.LayerData.toyPairedCrossBonds
Boltzmann.Molecule.LayerData.toyPairedCrossBonds_count_of_entry_routes
```

### ToyLayerChainCore.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainCore.lean) | SHA256: `afb333084ce7d3773741ffbc259081ecebb3be640e10a468aa70f09c4aa1285f`

```text
Boltzmann.Molecule.ToyLayerChainFixture.raw
Boltzmann.Molecule.ToyLayerChainFixture.bounds
Boltzmann.Molecule.ToyLayerChainFixture.layers
Boltzmann.Molecule.ToyLayerChainFixture.full
Boltzmann.Molecule.ToyLayerChainFixture.cmolecule
Boltzmann.Molecule.ToyLayerChainFixture.bond_iff
Boltzmann.Molecule.ToyLayerChainFixture.spine_top_fiber
Boltzmann.Molecule.ToyLayerChainFixture.spine_bottom_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_top_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_bottom_fiber
Boltzmann.Molecule.ToyLayerChainFixture.orientation
Boltzmann.Molecule.ToyLayerChainFixture.spine_lower_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.spine_upper_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.bad_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.oneArity
Boltzmann.Molecule.ToyLayerChainFixture.emptyArity
Boltzmann.Molecule.ToyLayerChainFixture.twoTop
Boltzmann.Molecule.ToyLayerChainFixture.twoBottom
Boltzmann.Molecule.ToyLayerChainFixture.spine_bottom_at
Boltzmann.Molecule.ToyLayerChainFixture.spine_top_at
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_bottom_at
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_top_at
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_bottom_at
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_top_at
Boltzmann.Molecule.ToyLayerChainFixture.spine_serial
Boltzmann.Molecule.ToyLayerChainFixture.spine_parentVia
Boltzmann.Molecule.ToyLayerChainFixture.side_parentVia
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_serial
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_serial
Boltzmann.Molecule.ToyLayerChainFixture.bad_at
Boltzmann.Molecule.ToyLayerChainFixture.bad_serial
Boltzmann.Molecule.ToyLayerChainFixture.bond_endpoints
Boltzmann.Molecule.ToyLayerChainFixture.parent_increases
Boltzmann.Molecule.ToyLayerChainFixture.parentAcyclic
Boltzmann.Molecule.ToyLayerChainFixture.layerWellFormed
Boltzmann.Molecule.ToyLayerChainFixture.portAtom_endpoint
Boltzmann.Molecule.ToyLayerChainFixture.two_distinct_atoms_edge_bond
Boltzmann.Molecule.ToyLayerChainFixture.noTwo
```

### ToyLayerChainFixture.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainFixture.lean) | SHA256: `439cad4af1a229da6a52489ed0f1bdaa2bdaefea830e47bc5e98c7f9da8bf78f`

```text
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_edges
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_atoms
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_edges_nodup
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_atoms_nodup
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_coverage
Boltzmann.Molecule.ToyLayerChainFixture.sideWalk
Boltzmann.Molecule.ToyLayerChainFixture.badWalk
Boltzmann.Molecule.ToyLayerChainFixture.linePathWellFormed
```

### ToyLayerChainGraph.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainGraph.lean) | SHA256: `3c42ac4111cec733b01c8329775a29f85095991419e6db1873d73de87b3a4b6c`

```text
Boltzmann.Molecule.ToyLayerChainFixture.mem_bottom
Boltzmann.Molecule.ToyLayerChainFixture.mem_upper
Boltzmann.Molecule.ToyLayerChainFixture.same_layer_bond_spine
Boltzmann.Molecule.ToyLayerChainFixture.layer_forest
Boltzmann.Molecule.ToyLayerChainFixture.cross_mem_iff
Boltzmann.Molecule.ToyLayerChainFixture.crossSpine
Boltzmann.Molecule.ToyLayerChainFixture.crossSide
Boltzmann.Molecule.ToyLayerChainFixture.crossSide_injective
Boltzmann.Molecule.ToyLayerChainFixture.cross_eq
Boltzmann.Molecule.ToyLayerChainFixture.cross_card
```

### ToyLayerChainNumerics.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainNumerics.lean) | SHA256: `43bb729cbe310c5aa3c27b0939ae285af639c702ce74b7537fe1102c95cce888`

```text
Boltzmann.Molecule.ToyLayerChainFixture.labeled
Boltzmann.Molecule.ToyLayerChainFixture.no_initial_link
Boltzmann.Molecule.ToyLayerChainFixture.initial_link_label_set
Boltzmann.Molecule.ToyLayerChainFixture.initial_link_count
Boltzmann.Molecule.ToyLayerChainFixture.layer_recollision_zero
Boltzmann.Molecule.ToyLayerChainFixture.layers_univ
Boltzmann.Molecule.ToyLayerChainFixture.rho_eq
Boltzmann.Molecule.ToyLayerChainFixture.upper_candidates
Boltzmann.Molecule.ToyLayerChainFixture.upper_candidates_nonempty
Boltzmann.Molecule.ToyLayerChainFixture.choose_previous
Boltzmann.Molecule.ToyLayerChainFixture.top_threshold
Boltzmann.Molecule.ToyLayerChainFixture.choose_upper
Boltzmann.Molecule.ToyLayerChainFixture.lower_candidates
Boltzmann.Molecule.ToyLayerChainFixture.paired_count_lt_v
Boltzmann.Molecule.ToyLayerChainFixture.lower_candidates_nonempty
Boltzmann.Molecule.ToyLayerChainFixture.choose_lower
Boltzmann.Molecule.ToyLayerChainFixture.numerical_route_interface_obstruction
Boltzmann.Molecule.ToyLayerChainFixture.arbitrary_separation_parameters
```

### ToyLayerChainRoots.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainRoots.lean) | SHA256: `99c14ac810fd0d3087ebf6e67a4de82ca2681270ec7cb2eed26c59556c73d896`

```text
Boltzmann.Molecule.ToyLayerChainFixture.moleculeData
Boltzmann.Molecule.ToyLayerChainFixture.wellFormed
Boltzmann.Molecule.ToyLayerChainFixture.atom_on_spine
Boltzmann.Molecule.ToyLayerChainFixture.lower_on_side
Boltzmann.Molecule.ToyLayerChainFixture.upper_on_side
Boltzmann.Molecule.ToyLayerChainFixture.bad_on_bad
Boltzmann.Molecule.ToyLayerChainFixture.cross_bottom
Boltzmann.Molecule.ToyLayerChainFixture.cross_top_iff
Boltzmann.Molecule.ToyLayerChainFixture.regular_lower_mem
Boltzmann.Molecule.ToyLayerChainFixture.regular_upper_mem
Boltzmann.Molecule.ToyLayerChainFixture.bad_mem
Boltzmann.Molecule.ToyLayerChainFixture.bottom_connection
Boltzmann.Molecule.ToyLayerChainFixture.layer_cases
Boltzmann.Molecule.ToyLayerChainFixture.root_crosses
Boltzmann.Molecule.ToyLayerChainFixture.clauseB
Boltzmann.Molecule.ToyLayerChainFixture.clauseD
Boltzmann.Molecule.ToyLayerChainFixture.connection_atoms
Boltzmann.Molecule.ToyLayerChainFixture.connected_crossings
Boltzmann.Molecule.ToyLayerChainFixture.connection_count
Boltzmann.Molecule.ToyLayerChainFixture.crossing_count_bottom
Boltzmann.Molecule.ToyLayerChainFixture.cross_top
Boltzmann.Molecule.ToyLayerChainFixture.crossing_count_top
Boltzmann.Molecule.ToyLayerChainFixture.middle_empty
Boltzmann.Molecule.ToyLayerChainFixture.no_exceptional
```

### ToyLayerConnections.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerConnections.lean) | SHA256: `950ffb3b8486b90bb91baf574b5c050a275ed95d7f1b54af07494a61411cd37a`

```text
Boltzmann.Molecule.LayerData.toyConnectionAtoms
Boltzmann.Molecule.LayerData.mem_toyConnectionAtoms
Boltzmann.Molecule.LayerData.toyConnectionAtoms_successor_eq_middle
Boltzmann.Molecule.LayerData.LineMeetsToyComponent
Boltzmann.Molecule.LayerData.ToyExceptionalComponent
Boltzmann.Molecule.LayerData.ToyCrossingConnected
Boltzmann.Molecule.LayerData.toyConnectedCrossings
Boltzmann.Molecule.LayerData.mem_toyConnectedCrossings
Boltzmann.Molecule.LayerData.toyConnectionCount
Boltzmann.Molecule.LayerData.toyConnectionCount_le_crossingCount
Boltzmann.Molecule.LayerData.toyConnectionCount_bottom_eq
Boltzmann.Molecule.LayerData.toyExceptionalComponents
Boltzmann.Molecule.LayerData.mem_toyExceptionalComponents
Boltzmann.Molecule.LayerData.toyCrossingConnected_of_exceptional
Boltzmann.Molecule.LayerData.component_forest_of_no_toyExceptionalComponents
Boltzmann.Molecule.LayerData.forest_of_no_toyExceptionalComponents
Boltzmann.Molecule.LayerData.crossing_unique_of_no_toyExceptionalComponents
Boltzmann.Molecule.LayerData.toyExceptionalComponents_card_le_connectedCrossings
Boltzmann.Molecule.LayerData.toyUpper_componentNumber_le_crossingCount
```

### ToyLayerForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerForest.lean) | SHA256: `dfbea35974fe126eaad9617f9ac34c4f915ce49e49262e09084f44fcd6bdac16`

```text
Boltzmann.Molecule.RawIncidence.toy_forest_union_of_unique_middle_attachment
Boltzmann.Molecule.LayerData.toyUpperAtoms_eq_top_union_middle
Boltzmann.Molecule.LayerData.toy_top_attachment_line_crosses
Boltzmann.Molecule.LayerData.toyUpper_forest_of_no_exceptional
```

### ToyLayerIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerIncidence.lean) | SHA256: `8c512a92928d54c8612f613180815e6c3f253f9599c251800ac310a430b13bf4`

```text
Boltzmann.Molecule.MoleculeData.toy_top_attachment_bond_unique
Boltzmann.Molecule.MoleculeData.toyUpper_forest_of_no_exceptional
```

### ToyLayerPaths.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerPaths.lean) | SHA256: `6f0cb106aa995d3b5781d2ea21c8547537f787240af5bd3f5f6b998e713464be`

```text
Boltzmann.Molecule.LayerData.toy_sameLine_connected_of_layer_convex
Boltzmann.Molecule.LayerData.toyUpper_sameLine_connected
Boltzmann.Molecule.LayerData.toyMiddle_sameLine_connected
Boltzmann.Molecule.LayerData.toyConnection_sameLine_connected
Boltzmann.Molecule.LayerData.toyMiddle_exceptional_card_le_connectedCrossings_of_paths
Boltzmann.Molecule.LayerData.toyUpper_componentNumber_le_crossingCount_of_paths
```

### ToyLayerRoots.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerRoots.lean) | SHA256: `625cbceefde1dafa6fe3758889dcced81c9babede7d748c29c750219f0f61462`

```text
Boltzmann.Molecule.MoleculeData.toy_interval_root_path
Boltzmann.Molecule.MoleculeData.toyUpper_root_path
Boltzmann.Molecule.MoleculeData.toyUpper_componentNumber_le_crossingCount
Boltzmann.Molecule.MoleculeData.toyMiddle_root_path
Boltzmann.Molecule.MoleculeData.toyMiddle_component_crossing
Boltzmann.Molecule.MoleculeData.toyMiddle_exceptional_card_le_connectedCrossings
Boltzmann.Molecule.MoleculeData.toy_crossing_has_upper_atom_or_crosses_upper
Boltzmann.Molecule.MoleculeData.toy_counted_without_upper_atom_card_le_crossingCount
```

### ToyLayerRouteObstruction.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerRouteObstruction.lean) | SHA256: `52f48333fa37946c0316251243e92dfeb0868aa5302a99e06a7afe1312aa3806`

```text
Boltzmann.Molecule.toy_layer_route_interface_obstruction
Boltzmann.Molecule.toy_layer_route_rooted_interface_obstruction
```

### ToyLayerSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelection.lean) | SHA256: `9630e2a5cbeba4833eae1937e30f8351da99a2ce4aeeed67ad1b31e0d577881c`

```text
Boltzmann.Molecule.LayerData.toyCrossingCount
Boltzmann.Molecule.LayerData.toyUpperAtoms
Boltzmann.Molecule.LayerData.toySelectedAtoms
Boltzmann.Molecule.LayerData.toyMiddleAtoms
Boltzmann.Molecule.LayerData.mem_toyUpperAtoms
Boltzmann.Molecule.LayerData.mem_toySelectedAtoms
Boltzmann.Molecule.LayerData.mem_toyMiddleAtoms
Boltzmann.Molecule.LayerData.toySelectedAtoms_eq_upper_union_lower
Boltzmann.Molecule.LayerData.toyUpperAtoms_disjoint_lower
Boltzmann.Molecule.LayerData.toyLower_not_parent_upper
Boltzmann.Molecule.LayerData.toyCrossingCount_top
Boltzmann.Molecule.ToyLayerSelection.candidates
Boltzmann.Molecule.ToyLayerSelection.mem_candidates
Boltzmann.Molecule.ToyLayerSelection.choose
Boltzmann.Molecule.ToyLayerSelection.choose_mem_allowed
Boltzmann.Molecule.ToyLayerSelection.choose_threshold
Boltzmann.Molecule.ToyLayerSelection.above_choose_below_threshold
Boltzmann.Molecule.ToyLayerSelection.above_choose_gap
Boltzmann.Molecule.ToyLayerSelection.rho_le_global_factor_choose
Boltzmann.Molecule.ToyLayerSelection.upperSuccessor
Boltzmann.Molecule.ToyLayerSelection.upperSuccessor_index
Boltzmann.Molecule.ToyLayerSelection.belowUpper
Boltzmann.Molecule.ToyLayerSelection.mem_belowUpper
Boltzmann.Molecule.ToyLayerSelection.lower_candidates_nonempty
Boltzmann.Molecule.ToyLayerSelection.two_stage_separation
```

### ToyLowest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLowest.lean) | SHA256: `82103ff68a0cec388a8c5755606dea03672024724cc7225498b6bad66acdcb4d`

```text
Boltzmann.Molecule.RawIncidence.toy_childless_eq_of_same_component
Boltzmann.Molecule.RawIncidence.toy_childless_card_le_components
Boltzmann.Molecule.RawIncidence.toy_children_card_le_two
Boltzmann.Molecule.RawIncidence.toyX_child_unique
Boltzmann.Molecule.RawIncidence.toyX_childless_card_le_components
Boltzmann.Molecule.RawIncidence.toy_degree_le_three_of_cut_neighbor
Boltzmann.Molecule.RawIncidence.toy_lowest_four_childless
```

### ToyMain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMain.lean) | SHA256: `5dddf3006d0d0bbe2cd41a98093716320cac6c669ca4fcc15279cbb923bd522d`

```text
Boltzmann.Molecule.RawIncidence.ToyMainKind
Boltzmann.Molecule.RawIncidence.ToyMainStage
Boltzmann.Molecule.RawIncidence.ToyMainState
Boltzmann.Molecule.RawIncidence.ToyMainAction
Boltzmann.Molecule.RawIncidence.ToyMainAction.atoms
Boltzmann.Molecule.RawIncidence.ToyMainAction.refinement
Boltzmann.Molecule.RawIncidence.ToyLowerThreeNeighbor
Boltzmann.Molecule.RawIncidence.toyMainCandidates
Boltzmann.Molecule.RawIncidence.ToyMainStep
Boltzmann.Molecule.RawIncidence.toyMainInitial
Boltzmann.Molecule.RawIncidence.ToyMainStep.remaining_eq
Boltzmann.Molecule.RawIncidence.toyMainCandidates_no_X_below
Boltzmann.Molecule.RawIncidence.toyMainCandidates_no_three_below
Boltzmann.Molecule.RawIncidence.ToyMainRun
```

### ToyMainCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainCount.lean) | SHA256: `135f7b55d6b29e9430d47c0f842448503a535d56cb23903d74a57de1b6975694`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementEntries
Boltzmann.Molecule.RawIncidence.ToyMainAction.entries
Boltzmann.Molecule.RawIncidence.toyMainEntries
Boltzmann.Molecule.RawIncidence.toyUpCount_append
Boltzmann.Molecule.RawIncidence.toy_singleton_not_thirtyThree
Boltzmann.Molecule.RawIncidence.toy_three_not_four
Boltzmann.Molecule.RawIncidence.toy_thirtyThree_not_singleton_shapes
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.refinement_counts
Boltzmann.Molecule.RawIncidence.toy_upperSplitPair_shapes
Boltzmann.Molecule.RawIncidence.toy_upperSplitPair_counts
Boltzmann.Molecule.RawIncidence.toy_upperPair_counts
Boltzmann.Molecule.RawIncidence.toy_lowerSingle_counts
Boltzmann.Molecule.RawIncidence.ToyMainAction.refinement_remaining
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_remaining
Boltzmann.Molecule.RawIncidence.ToyMainAction.isPairOrGreedy
Boltzmann.Molecule.RawIncidence.ToyMainAction.isFourEvent
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_counts
Boltzmann.Molecule.RawIncidence.ToyMainRun.refinement_counts
Boltzmann.Molecule.RawIncidence.toy_singleton_four_iff_degree
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_four_count
Boltzmann.Molecule.RawIncidence.ToyMainRun.refinement_four_count
```

### ToyMainElementary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainElementary.lean) | SHA256: `6356abb8a75248905c6f3ef53bcce0c546ddb724a20a5f9375816d49db0f8825`

```text
Boltzmann.Molecule.RawIncidence.toy_singleton_elementary_noTop
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_elementary_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_refinement_elementary
Boltzmann.Molecule.RawIncidence.toy_full_initial_noTop
Boltzmann.Molecule.RawIncidence.toyModelI_refinement_elementary
```

### ToyMainFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainFour.lean) | SHA256: `1a1b0856d38b976fed296ee9c6d0485de93aaab95fdcccfc5a5fdc5ada49b875`

```text
Boltzmann.Molecule.RawIncidence.ToyMainRun.entry_remaining_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.entry_focus_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.removed_marker_nodup
Boltzmann.Molecule.RawIncidence.ToyMainAction.fourMarker
Boltzmann.Molecule.RawIncidence.toyMainFourMarkers
Boltzmann.Molecule.RawIncidence.ToyMainAction.fourMarker_mem_atoms
Boltzmann.Molecule.RawIncidence.ToyMainStep.fourMarker_spec_modelI
Boltzmann.Molecule.RawIncidence.ToyModelI.childless_unique
Boltzmann.Molecule.RawIncidence.ToyMainRun.fourMarkers_same_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.fourMarkers_length_le_one_modelI
Boltzmann.Molecule.RawIncidence.ToyMainAction.isSplitPair
Boltzmann.Molecule.RawIncidence.toyMainFourMarkers_length
Boltzmann.Molecule.RawIncidence.ToyMainRun.exists_fourEvent_of_initial_four
Boltzmann.Molecule.RawIncidence.ToyMainRun.four_and_no_split_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.no_split_modelI
```

### ToyMainGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainGain.lean) | SHA256: `bebf43d16039d8b550f89a1b9aa4a7a770e352a07f55fc6b9bd36687fb886557`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.cross_charge_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.cross_charge_modelI
Boltzmann.Molecule.RawIncidence.toyMain_greedy_count_le_pairOrGreedy
Boltzmann.Molecule.RawIncidence.toyModelI_equation1103
Boltzmann.Molecule.RawIncidence.toyModelI_thirtyThree_lower_bound
Boltzmann.Molecule.RawIncidence.toy_proposition1107
Boltzmann.Molecule.RawIncidence.toy_proposition1107_exists
```

### ToyMainInvariant.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainInvariant.lean) | SHA256: `b99e2710323f1d9a75c15ad91374b8a0656420e1a75998e980c5d0b90a4a7236`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.focus_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.focus_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.lowest_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_entry_invariant
Boltzmann.Molecule.RawIncidence.ToyMainRun.atom_accounting
Boltzmann.Molecule.RawIncidence.ToyMainRun.entry_step
```

### ToyMainLower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainLower.lean) | SHA256: `04b4cf92d759d8d7ad79db6870f189f826059c01ae0e13befa95e0b2be5a5431`

```text
Boltzmann.Molecule.RawIncidence.ToyMainLowerInvariant
Boltzmann.Molecule.RawIncidence.toy_upper_single_lower_nearProper
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.inter
Boltzmann.Molecule.RawIncidence.ToyMainStep.lower_modelI
Boltzmann.Molecule.RawIncidence.toyMainLowerInvariant_initial
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_lower_entries
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_lower_final
```

### ToyMainMono.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainMono.lean) | SHA256: `6a716940c6f980ba5f8295ebea8f73df912966626344e4aede23180143b09f1d`

```text
Boltzmann.Molecule.RawIncidence.toy_noTop_cut
Boltzmann.Molecule.RawIncidence.ToyMainStep.noTop_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_noTop_entries
Boltzmann.Molecule.RawIncidence.toy_two_le_degree_noTop_at
Boltzmann.Molecule.RawIncidence.toy_three_le_degree_noTop_live_child
Boltzmann.Molecule.RawIncidence.ToyMainStep.upperPair_degree_modelI
```

### ToyMainPotential.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainPotential.lean) | SHA256: `acf235ecb66068eee8dd64a664fe3dd7c1ae17ec759b899a8d6f8f878290b423`

```text
Boltzmann.Molecule.RawIncidence.ToyMainAction.isLowerSingleChange
Boltzmann.Molecule.RawIncidence.ToyMainAction.isLowerGreedy
Boltzmann.Molecule.RawIncidence.toyLowerPotential_congr_state
Boltzmann.Molecule.RawIncidence.ToyProper.lowerPotential_cross_pair
Boltzmann.Molecule.RawIncidence.ToyMainStep.lowerPotential_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.lowerPotential_modelI
Boltzmann.Molecule.RawIncidence.toyLowerPotential_empty
Boltzmann.Molecule.RawIncidence.toyLowerPotential_initial_tree
Boltzmann.Molecule.RawIncidence.toyModelI_equation1104
```

### ToyMainTermination.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainTermination.lean) | SHA256: `2db3f7ae5ac33508a3d518b5e031a916cb26c3dc8547d7ea743092229d87b9b3`

```text
Boltzmann.Molecule.RawIncidence.ToyMainControlInvariant
Boltzmann.Molecule.RawIncidence.ToyMainStep.control_modelI
Boltzmann.Molecule.RawIncidence.toy_final_lower_has_three
Boltzmann.Molecule.RawIncidence.toyMain_modelI_progress
Boltzmann.Molecule.RawIncidence.toyMainMeasure
Boltzmann.Molecule.RawIncidence.ToyMainStep.measure_lt_modelI
Boltzmann.Molecule.RawIncidence.toyMain_modelI_exists_complete_run
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.preconnected
Boltzmann.Molecule.RawIncidence.ToyModelI.cross_nonempty
Boltzmann.Molecule.RawIncidence.toyModelI_exists_complete_run
```

### ToyModelIIComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIComplete.lean) | SHA256: `ae34074c091d90e6e84ffefeeef41c8cd56030346aa2fc1afe4ca86295d6556b`

```text
Boltzmann.Molecule.RawIncidence.toy_proposition1119
```

### ToyModelIILower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIILower.lean) | SHA256: `a074d35e057a7762a362a5d941c8c2ac8710db978b07d853cf15d818671fb1a1`

```text
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_singleton
Boltzmann.Molecule.RawIncidence.ToyUpRun.each_atom_once
Boltzmann.Molecule.RawIncidence.toyFreePiece_down_exists
Boltzmann.Molecule.RawIncidence.toyModelII_lower_down_exists
```

### ToyModelIIOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIOutputs.lean) | SHA256: `f61b628bcf877db997e477ee6a857fa9e804a8d18fc03149623ff4f4f5eac32d`

```text
Boltzmann.Molecule.RawIncidence.ToyModelIIOutput
Boltzmann.Molecule.RawIncidence.toyModelIIOutputs
Boltzmann.Molecule.RawIncidence.toyModelIIOutputAtoms
Boltzmann.Molecule.RawIncidence.toyModelIIOutputElementary
Boltzmann.Molecule.RawIncidence.toyModelIIOutputFour
Boltzmann.Molecule.RawIncidence.toyModelIIOutputThirtyThree
Boltzmann.Molecule.RawIncidence.toyModelIIOutput_lower_mem
Boltzmann.Molecule.RawIncidence.toyModelIIOutput_lower_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.atom_count
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.atom_count_complete
```

### ToyModelIIUpper.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIUpper.lean) | SHA256: `dd2204e23a07254b8dc493c49584a28a95f8fadc2df83b223972611ca6cd6f51`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.upper_complement
Boltzmann.Molecule.RawIncidence.toyModelII_upper_noTop
Boltzmann.Molecule.RawIncidence.toyModelII_upper_degree_four_of_not_X
Boltzmann.Molecule.RawIncidence.toyModelII_upper_degree_three_of_X
Boltzmann.Molecule.RawIncidence.toyModelII_upper_three_eq_X
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_eq_of_preconnected
Boltzmann.Molecule.RawIncidence.toyModelII_upper_initial
```

### ToyModels.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModels.lean) | SHA256: `eed5ce06cbcfe231f5659e76a836e172b7a60a8f4a3849307a038445b6021456`

```text
Boltzmann.Molecule.RawIncidence.ToyModelII
Boltzmann.Molecule.RawIncidence.ToyModelIII
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompStage
Boltzmann.Molecule.RawIncidence.ToyThreeCompState
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep
Boltzmann.Molecule.RawIncidence.toyThreeCompInitial
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.remaining_eq
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun
Boltzmann.Molecule.RawIncidence.ToyTwoConnStage
Boltzmann.Molecule.RawIncidence.ToyTwoConnState
Boltzmann.Molecule.RawIncidence.ToyUpperThreeParent
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep
Boltzmann.Molecule.RawIncidence.toyTwoConnInitial
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.remaining_eq
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConnLowerMeasure
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerMeasure_lt
Boltzmann.Molecule.RawIncidence.toyTwoConn_exists_lowerStep
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.append
Boltzmann.Molecule.RawIncidence.toyTwoConn_exists_lowerRun
Boltzmann.Molecule.RawIncidence.ToyUpRun.to_twoConnUpper
Boltzmann.Molecule.RawIncidence.toyTwoConn_exists_complete_run
```

### ToyPlusElementary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusElementary.lean) | SHA256: `4803c8e7c0ce6ac67494d2a5bb748e2dd889873883946644bff16c6f250387bc`

```text
Boltzmann.Molecule.RawIncidence.toy_two_le_degree_noBottom_at
Boltzmann.Molecule.RawIncidence.toy_singleton_elementary_noBottom
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.singleton_elementary
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.cross_pair_not_strict
Boltzmann.Molecule.RawIncidence.ToyMainStep.upperPair_degree_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_elementary_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_state_entries
Boltzmann.Molecule.RawIncidence.toyModelIPlus_refinement_elementary
Boltzmann.Molecule.RawIncidence.toyModelIPlus_refinement_counts
```

### ToyPlusFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusFour.lean) | SHA256: `444d53fbfd97f29b21da611ef96aadafc3d9594f5b587103f3dc8f839b1dd548`

```text
Boltzmann.Molecule.RawIncidence.toy_upper_boundary_degree
Boltzmann.Molecule.RawIncidence.toyPlus_candidates_nonempty
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.highest_four_mem_anchor
Boltzmann.Molecule.RawIncidence.ToyPlusAnchorFourInvariant
Boltzmann.Molecule.RawIncidence.toyPlusAnchorFourInvariant_initial
Boltzmann.Molecule.RawIncidence.ToyPlusAnchorFourInvariant.cut
Boltzmann.Molecule.RawIncidence.ToyMainStep.plusAnchorFourInvariant
Boltzmann.Molecule.RawIncidence.ToyModelIPlus.X_nonempty
Boltzmann.Molecule.RawIncidence.ToyMainRun.plus_anchorFour_entries
Boltzmann.Molecule.RawIncidence.ToyMainStep.fourMarker_spec_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_fourMarkers_childless
Boltzmann.Molecule.RawIncidence.toyModelIPlus_fourMarkers_bound
Boltzmann.Molecule.RawIncidence.toyModelIPlus_four_and_split_bound
```

### ToyPlusGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusGain.lean) | SHA256: `131f60cbf6668a4a971e1e58deb0d930608ed30695d7e41ea37f98e98ed8cc88`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.cross_charge_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainRun.cross_charge_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_equation1107
Boltzmann.Molecule.RawIncidence.toyModelIPlus_thirtyThree_lower_bound
Boltzmann.Molecule.RawIncidence.toy_proposition1114
Boltzmann.Molecule.RawIncidence.toy_proposition1114_exists
```

### ToyPlusInvariant.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusInvariant.lean) | SHA256: `027afce54c6b57af891242c3614b67f1f94e8f12ac07ff5e7c0f4c8b97be9256`

```text
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.noTop_of_focus_empty
Boltzmann.Molecule.RawIncidence.toy_port_ne_fixed_of_degree_four
Boltzmann.Molecule.RawIncidence.toyPlusStateInvariant_initial
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.choose
Boltzmann.Molecule.RawIncidence.toyPlus_candidate_strict
Boltzmann.Molecule.RawIncidence.toyPlus_emptyCandidates_strict
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.cut
```

### ToyPlusLower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusLower.lean) | SHA256: `71423e34221f690c6635f528dc0ba19991cca8deefad8b862c76c9a955a0979d`

```text
Boltzmann.Molecule.RawIncidence.ToyProper.congr_state
Boltzmann.Molecule.RawIncidence.toy_degreeTwo_no_live_child
Boltzmann.Molecule.RawIncidence.ToyMainStep.lower_modelIPlus
```

### ToyPlusMono.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusMono.lean) | SHA256: `304214c2c6ca2ea1240b72774da745a1559a4a47b2b93dacadd857d4dac18edf`

```text
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.reset
Boltzmann.Molecule.RawIncidence.toy_upper_focus_sdiff_lower
Boltzmann.Molecule.RawIncidence.ToyMainStep.plusStateInvariant
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelIPlus_state_entries
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelIPlus_state_final
```

### ToyPlusPotential.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusPotential.lean) | SHA256: `297ce8b8b15b4133d647ccdbc946c7e6834721804589077cdcde48a6b7cffd04`

```text
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.degreeTwo_no_lower_neighbor
Boltzmann.Molecule.RawIncidence.ToyMainStep.lowerPotential_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainRun.lowerPotential_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_equation1104
```

### ToyPlusTermination.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusTermination.lean) | SHA256: `ba7addccb1fa4c087c9b1ab92d40984be98c86361e785b3faa6c7c8174a9a529`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.control_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainStep.toPlus_of_not_select
Boltzmann.Molecule.RawIncidence.toyMain_modelIPlus_progress
Boltzmann.Molecule.RawIncidence.ToyMainStep.measure_lt_modelIPlus
Boltzmann.Molecule.RawIncidence.toyMain_modelIPlus_exists_complete_run
Boltzmann.Molecule.RawIncidence.ToyModelIPlus.cross_nonempty
Boltzmann.Molecule.RawIncidence.toyModelIPlus_exists_complete_run
```

### ToyProper.lean

[Source](../Boltzmann/Molecule/Cutting/ToyProper.lean) | SHA256: `5fcff7bcb793bc173f5b2b1f09c5caf93a90ead15bccd8bd36c6927c266e69d3`

```text
Boltzmann.Molecule.RawIncidence.ToyNearProper
Boltzmann.Molecule.RawIncidence.ToyNearProper.degree_three_or_four
Boltzmann.Molecule.RawIncidence.ToyNearProper.pair_has_changed
Boltzmann.Molecule.RawIncidence.ToyNearProper.pair_external_reference_four
Boltzmann.Molecule.RawIncidence.ToyNearProper.triple_has_changed
Boltzmann.Molecule.RawIncidence.ToyNearProper.triple_external_reference_four
Boltzmann.Molecule.RawIncidence.toy_lower_connected_degree_cut
Boltzmann.Molecule.RawIncidence.toy_degree_cut_of_not_adjacent
Boltzmann.Molecule.RawIncidence.ToyProper.subset
Boltzmann.Molecule.RawIncidence.ToyProper.of_degree_eq
Boltzmann.Molecule.RawIncidence.ToyNearProper.cut_connected
Boltzmann.Molecule.RawIncidence.toy_forest_subset
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.preconnected
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.nearProper
Boltzmann.Molecule.RawIncidence.toy_greedy_exists_of_not_proper
Boltzmann.Molecule.RawIncidence.ToyGreedyRun
Boltzmann.Molecule.RawIncidence.ToyGreedyRun.nearProper
Boltzmann.Molecule.RawIncidence.ToyGreedyRun.no_degree_two
Boltzmann.Molecule.RawIncidence.toy_greedy_normalization_exists
Boltzmann.Molecule.RawIncidence.ToyProper.nearProper_single_change
Boltzmann.Molecule.RawIncidence.ToyProper.erase_external
Boltzmann.Molecule.RawIncidence.ToyProper.cut_connected
Boltzmann.Molecule.RawIncidence.ToyProper.erase_three
```

### ToyRefinementCounts.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementCounts.lean) | SHA256: `41c6eb7b66f148af4df7266a032d58996f6aa35d8ef9b0d8021ed6173a75b259`

```text
Boltzmann.Molecule.RawIncidence.ToyMainAction.nestedEntries
Boltzmann.Molecule.RawIncidence.ToyMainAction.nestedEntries_eq_map
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_foldl
Boltzmann.Molecule.RawIncidence.ToyMainAction.nested_remaining_empty
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_shapes
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_counts
Boltzmann.Molecule.RawIncidence.ToyMainStep.actual_refinement_counts
```

### ToyRefinementDegree.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementDegree.lean) | SHA256: `17e08e1647423ef7ea15579153d5b306685c01c5a507d0cb40f8d405231fa29f`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_image
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_eq_iff
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_piecePorts_image
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_degree_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_fixedPorts_image_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_fixedSide_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_twoAt_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_three_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_four_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_two_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_bond_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_thirtyThree_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_fortyFour_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_elementary_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_degree
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_fixedPorts_image
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_twoAt
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_two
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_three
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_four
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_bond
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_thirtyThree
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_fortyFour
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_elementary
```

### ToyRefinementEntries.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementEntries.lean) | SHA256: `e778afd5bb6240b8b0a542f28a74dad0c5ae4639647582901369256b58f46853`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_sdiff
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_eq_univ
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_remaining
Boltzmann.Molecule.RawIncidence.toyRefinementState
Boltzmann.Molecule.RawIncidence.toyRefinementEntries_transport
Boltzmann.Molecule.RawIncidence.toyRefinementEntries_position
Boltzmann.Molecule.RawIncidence.ToyMainAction.refinement_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_pairwise
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_semantics
```

### ToyRefinementNested.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementNested.lean) | SHA256: `884f14dabbfbba557977483e53297b774f24d15a8a31f5a7dba6703bfcb375ad`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_piece_form
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_form
```

### ToyRefinementPiece.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementPiece.lean) | SHA256: `3a4fe97ad2f9663c8abba9e9913420a7a6c08568cf5c3a9dbf19964e1fcf8c16`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementPiece
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms
Boltzmann.Molecule.RawIncidence.mem_toyRefinementAtoms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_isCMolecule
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_mem_segmentAtoms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_intact_iff
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_seesAtom
Boltzmann.Molecule.RawIncidence.toyRefinement_original_piece_form
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_initial_form
Boltzmann.Molecule.RawIncidence.toyRefinement_boundary_port_unique
Boltzmann.Molecule.RawIncidence.toyRefinement_boundary_segment_inter
```

### ToyRegionSigma.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRegionSigma.lean) | SHA256: `518dead92f90c61eb17942de5c1538da975ebae0ddc16feea3fb5cb36d654915`

```text
Boltzmann.Molecule.RawIncidence.toyRegionPorts
Boltzmann.Molecule.RawIncidence.toyLiveEdges_sdiff
Boltzmann.Molecule.RawIncidence.toyRegionPortEdges_subset_live
Boltzmann.Molecule.RawIncidence.toyRegionPorts_card
Boltzmann.Molecule.RawIncidence.toy_internal_bond_port_mem
Boltzmann.Molecule.RawIncidence.toyRegionPorts_internal_bond_bound
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_region
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_connected_lower
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_two_mark_positive
Boltzmann.Molecule.RawIncidence.toy_two_region_ports_internal_bond
Boltzmann.Molecule.RawIncidence.toyRegionPorts_handshake
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_degree_bond_formula
```

### ToyRegionTree.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRegionTree.lean) | SHA256: `e8e7449ef55cd7dd159f6cbe9d4062c7a4f4721413d27cd1fab134a6d51759b3`

```text
Boltzmann.Molecule.RawIncidence.toyBondGraphEdgeWithin
Boltzmann.Molecule.RawIncidence.toyBondGraphEdgeWithin_injective
Boltzmann.Molecule.RawIncidence.toyBondGraphEdgeWithin_surjective
Boltzmann.Molecule.RawIncidence.toy_bondNumberWithin_add_one_eq_card_of_tree
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_tree_eq_three_count_sub_one
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_two_mark_tree_eq_one
```

### ToyRelativeSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRelativeSelection.lean) | SHA256: `06eadf4211e4cfc6b2fbd26fc029d5b34ad25de7ca52c2b14aa6a3cfd4aea8ec`

```text
Boltzmann.Molecule.RawIncidence.toy_mem_descendantsIn_iff
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_noBottom
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn.union
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_preconnected
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_eq_insert_biUnion
Boltzmann.Molecule.RawIncidence.toy_exists_boundary_within
Boltzmann.Molecule.RawIncidence.toy_relative_two_marked_descendants
Boltzmann.Molecule.RawIncidence.toy_relative_two_marked_small_descendants
Boltzmann.Molecule.RawIncidence.toy_lemma1116_relative
```

### ToySelectedState.lean

[Source](../Boltzmann/Molecule/Cutting/ToySelectedState.lean) | SHA256: `383bc5ed681cf205e4c3e3366134942beac1559402bde87324e55810c21f5d62`

```text
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_eq_selected
Boltzmann.Molecule.RawIncidence.toy_selected_port_not_fixed
Boltzmann.Molecule.RawIncidence.toy_selected_portForm
Boltzmann.Molecule.RawIncidence.toy_selected_noTop
Boltzmann.Molecule.RawIncidence.toy_selected_noBottom
```

### ToyThreeClosure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeClosure.lean) | SHA256: `203b317b71183a7d3cf42dc5b1fd9bd3206eb24326b4b20095ac8cf70e23bd1d`

```text
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents
Boltzmann.Molecule.RawIncidence.toyThreeClosure
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_mem_of_meets
Boltzmann.Molecule.RawIncidence.toyThreeClosure_contains
Boltzmann.Molecule.RawIncidence.toyThreeClosure_subset
Boltzmann.Molecule.RawIncidence.toyThreeClosure_inter_three
Boltzmann.Molecule.RawIncidence.toyThreeClosure_three_component_count
Boltzmann.Molecule.RawIncidence.toyThreeClosure_closed_at_three
Boltzmann.Molecule.RawIncidence.toyThreeClosure_preconnected
Boltzmann.Molecule.RawIncidence.toy_no_boundary_degree_unchanged
Boltzmann.Molecule.RawIncidence.toyThreeClosure_boundary_old_degree_four
Boltzmann.Molecule.RawIncidence.toyThreeClosure_remaining_degrees
Boltzmann.Molecule.RawIncidence.toyThreeClosure_new_three_carrier
```

### ToyThreeCompAggregate.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAggregate.lean) | SHA256: `5a9f5eb94996df385924daf723c3ba6dc639eb3d6fe2669e9f9bbefa76b917d5`

```text
Boltzmann.Molecule.RawIncidence.toy_bondSimpleGraph_acyclic_of_subset
Boltzmann.Molecule.RawIncidence.toyThreeClosure_isTree
Boltzmann.Molecule.RawIncidence.ToyUpRun.atom_count_eq_removed_inter
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_unmarked_two_or_pair_bound
Boltzmann.Molecule.RawIncidence.ToyUpRun.entry_step_exists
Boltzmann.Molecule.RawIncidence.ToyUpRun.entry_remaining_subset
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_remote_atoms_accepted
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_remote_attachment_bound
```

### ToyThreeCompCharge.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompCharge.lean) | SHA256: `b1b21d0602603733b5a90a8b19dce06e2e3c968e188393b6007e59dc93cae5e7`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_family_card_le_two_mul_children
Boltzmann.Molecule.RawIncidence.toyThreeBoundaryAtoms
Boltzmann.Molecule.RawIncidence.toyThreeAttachmentAtoms
Boltzmann.Molecule.RawIncidence.toyThreeBoundary_parent_in_attachment
Boltzmann.Molecule.RawIncidence.toyThreeBoundary_card_le_two_mul_attachment
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_card_le_marks_add_boundary
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_card_le_two_add_twice_attachments
Boltzmann.Molecule.RawIncidence.toyThreeMeetingComponents
Boltzmann.Molecule.RawIncidence.toyThreeRemoteBoundaryAtoms
Boltzmann.Molecule.RawIncidence.toyThreeRemoteAttachmentAtoms
Boltzmann.Molecule.RawIncidence.toyThreeRemoteAttachment_degree_four
Boltzmann.Molecule.RawIncidence.toyThreeRemoteBoundary_card_le_two_mul_attachment
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_covered_by_meeting_and_remote
Boltzmann.Molecule.RawIncidence.toyThreeMeetingComponents_card_le_marks
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_card_le_marks_add_twice_remote
```

### ToyThreeCompCleanup.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompCleanup.lean) | SHA256: `b1da0dc317e766c48ac8c2aedef1a454189b3474de15217f9e3e082700d20e44`

```text
Boltzmann.Molecule.RawIncidence.toy_mem_retained_atoms
Boltzmann.Molecule.RawIncidence.toy_component_complement_closed
Boltzmann.Molecule.RawIncidence.toy_component_marks_after_remove_component
Boltzmann.Molecule.RawIncidence.toy_retained_atoms_remove_one_component
Boltzmann.Molecule.RawIncidence.toy_component_positive_after_remove_component
Boltzmann.Molecule.RawIncidence.toy_retained_atoms_eq_of_no_one
Boltzmann.Molecule.RawIncidence.toyThreeComp_cleanup_ones_exists
```

### ToyThreeCompEquation.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompEquation.lean) | SHA256: `69b1b48e4261ef2056976f54704600e5aa115eef9852d889bd9ad4b1e1945d07`

```text
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_charge_bounds
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_equation1112
```

### ToyThreeCompGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompGain.lean) | SHA256: `73dcbea282d133f928c454cd40d7e803bf8c4bae3eb79b1a57c5d7a23d046355`

```text
Boltzmann.Molecule.RawIncidence.toyUpStep_cut_subset_focus_of_three_or_four
Boltzmann.Molecule.RawIncidence.ToyUpRun.complement_survives_of_three_or_four
Boltzmann.Molecule.RawIncidence.toy_not_two_of_three_or_four
Boltzmann.Molecule.RawIncidence.ToyUpRun.two_mark_sweep_has_thirtyThree
Boltzmann.Molecule.RawIncidence.toyUpStep_not_four_below_marked_source
Boltzmann.Molecule.RawIncidence.ToyUpRun.four_count_zero_below_marked_source
```

### ToyThreeCompIteration.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompIteration.lean) | SHA256: `28012dfd8e64b3e8946ef7d1aa53caf8fc7724d0beeb609dc287e50f027875a0`

```text
Boltzmann.Molecule.RawIncidence.toy_bondComponentNumber_empty
Boltzmann.Molecule.RawIncidence.toyComponentPotential_empty
Boltzmann.Molecule.RawIncidence.toyThreeComp_complete_exists
Boltzmann.Molecule.RawIncidence.toyThreeComp_upper_partition_exists
```

### ToyThreeCompLoop.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompLoop.lean) | SHA256: `fcd303efca4d384a03e8b1486cbccb4f05b3ceeb5eb57a58c2f691120631f35d`

```text
Boltzmann.Molecule.RawIncidence.toyThreeComp_upStep_remaining
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_complement_survives
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.append
Boltzmann.Molecule.RawIncidence.ToyThreeCompCleanupInvariant
Boltzmann.Molecule.RawIncidence.toyThreeComp_cleanup_twos_exists
Boltzmann.Molecule.RawIncidence.toyThreeComp_cut_exact_closure_phases
Boltzmann.Molecule.RawIncidence.toyThreeComp_cut_exact_closure
```

### ToyThreeCompLoopGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompLoopGain.lean) | SHA256: `bbbd1363511e2438d327d42e40a9038bce885a6af89635196cf6d4c23de7e426`

```text
Boltzmann.Molecule.RawIncidence.toyThreeComp_loop_gain_exists
```

### ToyThreeCompOne.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompOne.lean) | SHA256: `63f1973f67adbb79daf39558f9fa377f01504cb0e15e45f34ac2978444cd470b`

```text
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_closed
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_preconnected
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_noBottom
Boltzmann.Molecule.RawIncidence.toyThreeClosure_component_eq
Boltzmann.Molecule.RawIncidence.toy_degree_after_remove_component
Boltzmann.Molecule.RawIncidence.toyThreeComp_remove_one_component_exists
```

### ToyThreeCompPartition.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPartition.lean) | SHA256: `35e8f48a2d549a8c19ed1564fe4b2c43c6a9528e3219546767928c6e79059aae`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.focus_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.entry_atoms_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.pairwise_disjoint_cuts
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.mem_cut_of_missing
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.cut_cover_iff
```

### ToyThreeCompPotential.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotential.lean) | SHA256: `11a307ad7937b690a4e4e56b428528e36a2a611f6b6ed313f5e4c27e2a3105b5`

```text
Boltzmann.Molecule.RawIncidence.toyThreeRetainedComponents
Boltzmann.Molecule.RawIncidence.toyThreeRetainedAtoms
Boltzmann.Molecule.RawIncidence.mem_toyThreeRetainedComponents
Boltzmann.Molecule.RawIncidence.toy_degreeThree_union_component_drop
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_compl
Boltzmann.Molecule.RawIncidence.toyThreeClosure_old_component_partition
```

### ToyThreeCompPotentialCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialCarriers.lean) | SHA256: `c95ff43344eb44a7e74aa11c4fa407e6ee020e6f607b3265a9a7ad2e8c551bd9`

```text
Boltzmann.Molecule.RawIncidence.toy_mem_bondComponentAtoms
Boltzmann.Molecule.RawIncidence.toy_degree_selected_components
Boltzmann.Molecule.RawIncidence.toy_three_selected_components
Boltzmann.Molecule.RawIncidence.toyThreeClosure_old_marks_retained
Boltzmann.Molecule.RawIncidence.toyThreeClosure_retained_three_carrier
```

### ToyThreeCompPotentialCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialCount.lean) | SHA256: `2b11d66a824749847cb0741a3766754e884713371c9207fae97645b28fda53f8`

```text
Boltzmann.Molecule.RawIncidence.toy_retained_boundary_card
Boltzmann.Molecule.RawIncidence.toy_equation1113
Boltzmann.Molecule.RawIncidence.toy_equation1114
Boltzmann.Molecule.RawIncidence.toy_equation1115_numeric
Boltzmann.Molecule.RawIncidence.toy_equation1115_potential
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_equation1111
```

### ToyThreeCompPotentialForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialForest.lean) | SHA256: `b74db66cb9aeb80b12747ad9620825947acd77a3a3236b95ef94743778e9a43d`

```text
Boltzmann.Molecule.RawIncidence.toy_forest_selected_boundary_card
Boltzmann.Molecule.RawIncidence.toy_forest_component_difference_retained
```

### ToyThreeCompPotentialForestGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialForestGain.lean) | SHA256: `bca1900d8500c3f9ae74a8251ad5d4eab2e74d162ded35e4101604bd8dd9491c`

```text
Boltzmann.Molecule.RawIncidence.toy_equation1113_forest
Boltzmann.Molecule.RawIncidence.toy_equation1115_potential_forest
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_equation1111_forest
```

### ToyThreeCompPotentialForestMarks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialForestMarks.lean) | SHA256: `2be3c8483928c5109c0f5df5b29f04ff62b8d0494476ca977a45f99df21c4ad8`

```text
Boltzmann.Molecule.RawIncidence.toyThreeClosure_old_marks_retained_forest
Boltzmann.Molecule.RawIncidence.toyThreeClosure_retained_three_carrier_forest
Boltzmann.Molecule.RawIncidence.toy_equation1114_forest
Boltzmann.Molecule.RawIncidence.toyThreeClosure_components_have_mark
```

### ToyThreeCompPotentialUntouched.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialUntouched.lean) | SHA256: `94c5e8ea69100802a9c7c5ca34ff91e106024c7aa2450d216f8c878df7ef8745`

```text
Boltzmann.Molecule.RawIncidence.toy_complement_component_closed_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_complement_component_carrier_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_complement_component_degree_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_complement_component_marks_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_untouched_components_retained
```

### ToyThreeCompRemote.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompRemote.lean) | SHA256: `78f5cb645f440b23fe1cf222717743c870c6ac345f4eb7bbfa2db6eaaf0463b8`

```text
Boltzmann.Molecule.RawIncidence.toyThreeRemote_component_not_in_region
Boltzmann.Molecule.RawIncidence.toyThreeRemote_unique_attachment
Boltzmann.Molecule.RawIncidence.toyThreeRemote_degree_unchanged
Boltzmann.Molecule.RawIncidence.toyThreeRemote_upStep_preserves_component
Boltzmann.Molecule.RawIncidence.ToyUpRun.remote_boundary_degree_at_entries
Boltzmann.Molecule.RawIncidence.toyThreeRemote_degree_three_cut_is_thirtyThree
```

### ToyThreeCompRun.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompRun.lean) | SHA256: `567cbfc8ee0d318fa32573994862a2e101d415616b463901b7b229571cd79f64`

```text
Boltzmann.Molecule.RawIncidence.toy_degree_le_three_of_missing_neighbor
Boltzmann.Molecule.RawIncidence.toyThreeComp_exists_region_three
Boltzmann.Molecule.RawIncidence.ToyThreeCompSweepInvariant
Boltzmann.Molecule.RawIncidence.toyUpStep_remaining_subset
Boltzmann.Molecule.RawIncidence.toyThreeComp_sweep_progress
Boltzmann.Molecule.RawIncidence.toyThreeComp_sweep_exists
Boltzmann.Molecule.RawIncidence.toyThreeComp_selected_region_sweep
```

### ToyThreeCompSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompSelection.lean) | SHA256: `d17f525f5d1d3fbe3e76add1a50b26614e0de384706a59530cfce867cdb23167`

```text
Boltzmann.Molecule.RawIncidence.toy_component_three_carrier
Boltzmann.Molecule.RawIncidence.toyThreeComp_select_region_exists
```

### ToyThreeCompSupport.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompSupport.lean) | SHA256: `7ca116379d8c82af66341048412e23f286af2f52c7c7e0038382d1bbe5a80589`

```text
Boltzmann.Molecule.RawIncidence.toy_newlyFixed_neighbor_of_subset
Boltzmann.Molecule.RawIncidence.toy_boundary_degree_unchanged_while_neighbor_survives
Boltzmann.Molecule.RawIncidence.toyThreeClosure_outside_degree_ge_three
Boltzmann.Molecule.RawIncidence.toyThreeComp_upStep_cut_subset_closure
Boltzmann.Molecule.RawIncidence.toy_old_three_adjacent_cut_le_two
Boltzmann.Molecule.RawIncidence.toyThreeClosure_removed_after_region_and_twos
```

### ToyThreeCompTrace.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompTrace.lean) | SHA256: `9c77bd5360ab8aad163dbb646dcff8fdc462f989d1c3344da7d765501ab34377`

```text
Boltzmann.Molecule.RawIncidence.ToyUpRun.append
Boltzmann.Molecule.RawIncidence.ToyUpRun.retarget_empty_focus
Boltzmann.Molecule.RawIncidence.toyThreeComp_exact_closure_trace_exists
Boltzmann.Molecule.RawIncidence.toyUpCount_eq_filtered_observation_count
Boltzmann.Molecule.RawIncidence.toyUpCount_eq_of_nonempty_observations
Boltzmann.Molecule.RawIncidence.toyThreeComp_closure_gain_exists
```

### ToyThreeCompUp.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompUp.lean) | SHA256: `2530ac538bf3e51121d1f4e66ecca11c8cc60fbc2e9704d5b66c75a20de52ab9`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_mem_of_noTop
Boltzmann.Molecule.RawIncidence.toy_ancestor_mem_of_noTop
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn.mem_of_descendant
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_subset_region
Boltzmann.Molecule.RawIncidence.toy_region_lowest_three_is_global
Boltzmann.Molecule.RawIncidence.toyThreeComp_chooseThree_is_upStep
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn.shrink
Boltzmann.Molecule.RawIncidence.toyThreeComp_active_cut_elementary
```

### ToyTwoConnCompleteGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnCompleteGain.lean) | SHA256: `79e00e664944e73e9092317aca7da86bdaff273f94974989a8bf74845ce505b4`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_of_live_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.split_complete_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_covered_eq_twoConnections
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_twoConnections_le_two_mul_thirtyThree
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_half_twoConnections_le_thirtyThree
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_modelIII_gain
```

### ToyTwoConnCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnCount.lean) | SHA256: `127de3d274363f38ce302b58401414fb136900cb401d9db47336ab6a17bf5645`

```text
Boltzmann.Molecule.RawIncidence.toyTwoConnCovered
Boltzmann.Molecule.RawIncidence.mem_toyTwoConnCovered
Boltzmann.Molecule.RawIncidence.toyTwoConnCovered_nil
Boltzmann.Molecule.RawIncidence.toyTwoConnCovered_cons
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.covered_card_le_two
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_card_le_two_mul_count
```

### ToyTwoConnFinal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnFinal.lean) | SHA256: `5de87237599d51e54714006ba310075b1dc9c004f56afe7edd3d88f7c8bdbaa1`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStateInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConn_initial_stateInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.stateInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.stateInvariant_entries
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.stateInvariant_final
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.pieceIsElementary
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.pieceIsElementary_entries
Boltzmann.Molecule.RawIncidence.toyTwoConn_refinement_elementary
```

### ToyTwoConnForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnForest.lean) | SHA256: `93c88fdbec1dbe2023913cb0af3aa0f761add755d6395029f08b0633b6b64d94`

```text
Boltzmann.Molecule.RawIncidence.toyTwoConn_lower_degree_after_connected_cut
Boltzmann.Molecule.RawIncidence.toyTwoConn_lower_three_at_boundary
```

### ToyTwoConnFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnFour.lean) | SHA256: `968f6f4a7511c62e153ea0505a10ed3618402fd5bdf2594d18c19a126cc9c5ae`

```text
Boltzmann.Molecule.RawIncidence.toy_isOvConnected_of_bond_preconnected
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_cut_nonempty
Boltzmann.Molecule.RawIncidence.ToyTwoConnCarrierInvariant.upper_remaining_ne_univ
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.not_four_of_removed_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.four_of_remaining_univ
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.four_count_zero_of_removed_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.four_count_eq_one_of_remaining_univ
Boltzmann.Molecule.RawIncidence.toyTwoConn_four_count_eq_one
```

### ToyTwoConnGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnGain.lean) | SHA256: `ae5b734d7527bff1b65c03b947009d70e143bdf72921dc22b89fafd49054bbb0`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.upper_cut_has_lower_pair
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.upper_three_of_one_missing_child
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_of_one_missing_child
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_of_two_children
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_eq_twoConnections
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.twoConnections_le_two_mul_thirtyThree
```

### ToyTwoConnIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnIncidence.lean) | SHA256: `82951579ac07db185cd724325ec10c1abc3a88549f8cdc51dfe4fe71eb5e9354`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_card_le_two
Boltzmann.Molecule.RawIncidence.toyTwoConnection_distinct_lower_children
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_pair_isThirtyThree
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_three_forces_pair
```

### ToyTwoConnLower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnLower.lean) | SHA256: `b3034b786131822ff4e0cd37b339061c6ff6bfefbfaf63270fff8a65462bc7ec`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConn_initial_lowerTreeInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_degree_restore
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_three_or_four
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_three_has_boundary
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_boundary_three
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.no_three_removed_empty
```

### ToyTwoConnLowerRun.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnLowerRun.lean) | SHA256: `7230b16cadf2f9539b72db749db1002cc4e9aa70bf93d22d9c4f6b375f92c736`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lower_of_final_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.entries_lower_of_final_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lowerTreeInvariant_final
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lowerTreeInvariant_entries
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.focus_three_of_removed_nonempty
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_cut_three_of_removed_nonempty
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_piece_shape
```

### ToyTwoConnLowerStep.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnLowerStep.lean) | SHA256: `c66711f96b90af50ea99d28bc8818cd08d70cc4d0e5931a91a714dd98d52d306`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerTreeInvariant_focused
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerTreeInvariant
```

### ToyTwoConnMono.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnMono.lean) | SHA256: `2d17d6b0f1d8ef4294435a0843209a50a0ba09b49f82be0a18041b2227c9793c`

```text
Boltzmann.Molecule.RawIncidence.toy_child_unique_of_degree_three_noTop
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_upper_cut_no_surviving_child
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_noTop_upper
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_of_next_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lower_noTop_entries
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_degree_eq_cut_lower_part
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_missing_upper_no_parent
Boltzmann.Molecule.RawIncidence.toyTwoConn_lower_degree_eq_restore_upper
```

### ToyTwoConnOrder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnOrder.lean) | SHA256: `a4645ce4f21a05b4da598660f66d27479feea92fc52af63d92e3d902adab8ecd`

```text
Boltzmann.Molecule.RawIncidence.toyTwoConn_lowest_ancestor_or_missing_child
Boltzmann.Molecule.RawIncidence.toyTwoConn_lowest_eq_surviving_anchor
Boltzmann.Molecule.RawIncidence.toyTwoConn_removed_connected_next
```

### ToyTwoConnResult.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnResult.lean) | SHA256: `ecc6e9894f0729ef6b9daaf75ba9cbe7b19c9231dbd107fdebdb0969adbacc81`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.cross_nonempty_of_pos
Boltzmann.Molecule.RawIncidence.toy_proposition1122
Boltzmann.Molecule.RawIncidence.toy_proposition1122_exists
```

### ToyTwoConnRun.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnRun.lean) | SHA256: `113491d7ac6acbabd0c33fa5461553867c8e86c99b00833dae51dce6b9af473a`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnCarrierInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConn_initial_carrierInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.carrierInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_atoms_equal
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.entry_atoms_subset
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.pairwise_disjoint_cuts
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.mem_cut_of_missing
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lower_atoms_equal
```

### ToyUp.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUp.lean) | SHA256: `7a1747c16c2d422abad27296dd699ba2bc8d429132f09ded0885a4c057fef449`

```text
Boltzmann.Molecule.RawIncidence.toy_oSerialChain_eq
Boltzmann.Molecule.RawIncidence.toy_sameMaximalOvSegment_iff
Boltzmann.Molecule.RawIncidence.toy_ovParent_iff_parent
Boltzmann.Molecule.RawIncidence.toy_ovParentIn_iff
Boltzmann.Molecule.RawIncidence.toy_hasDegThreeOvNeighbour_iff
Boltzmann.Molecule.RawIncidence.ToyUpRun
Boltzmann.Molecule.RawIncidence.ToyUpRun.upReaches
Boltzmann.Molecule.RawIncidence.toyUpRun_of_upReaches
Boltzmann.Molecule.RawIncidence.toyUp_exists_complete_run
Boltzmann.Molecule.RawIncidence.toyUp_initial_invariant
Boltzmann.Molecule.RawIncidence.ToyUpRun.entry_spec
Boltzmann.Molecule.RawIncidence.toyUp_mono_and_elementary
Boltzmann.Molecule.RawIncidence.toyUpCount
Boltzmann.Molecule.RawIncidence.toyUpCount_nil
Boltzmann.Molecule.RawIncidence.toyUpCount_cons
Boltzmann.Molecule.RawIncidence.ToyUpRun.upTrace
Boltzmann.Molecule.RawIncidence.ToyUpRun.isFull_of_countFour_pos
Boltzmann.Molecule.RawIncidence.toyUp_four_count
```

### ToyUpAtomAccounting.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpAtomAccounting.lean) | SHA256: `03fefddd8d188d2d6fc89ab5b5d29bfd222e5e211f2c7c05ac70f56be4708635`

```text
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_nil
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_cons
Boltzmann.Molecule.RawIncidence.ToyUpRun.atom_count_conservation
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_mono_carrier
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_le_all
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_eq_all_of_accepts
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_inter_eq
Boltzmann.Molecule.RawIncidence.toyUpStep_three_cut_subset_focus
Boltzmann.Molecule.RawIncidence.ToyUpRun.three_atom_count_le_region_marks
Boltzmann.Molecule.RawIncidence.toy_cut_atom_mark_accounting
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_mark_accounting
Boltzmann.Molecule.RawIncidence.ToyUpRun.shapes_of_no_four
```

### ToyUpCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpCount.lean) | SHA256: `23ead62809d0d0525c5e8fa64b2cf5ad09c8b52eade0547cc91fc7c2cb5e1026`

```text
Boltzmann.Molecule.RawIncidence.toy_ovAdjacent_of_degreeIn_erase_lt
Boltzmann.Molecule.RawIncidence.toyUp_cutSingle_preserves_no_degree_two
Boltzmann.Molecule.RawIncidence.toyUpCount_eq_zero_iff
Boltzmann.Molecule.RawIncidence.ToyUpRun.three_or_four_of_no_thirtyThree
```

### ToyUpCriterion.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpCriterion.lean) | SHA256: `80e7cf6b38710684c9ccd7134db7c2ac74a81c5352cdd8d6c331435024caa0fc`

```text
Boltzmann.Molecule.RawIncidence.toy_segmentAtoms_nonempty_iff
Boltzmann.Molecule.RawIncidence.toyLiveEdges_univ
Boltzmann.Molecule.RawIncidence.toy_initial_handshake
Boltzmann.Molecule.RawIncidence.toyInitialThreeAtoms
Boltzmann.Molecule.RawIncidence.toy_initial_degree_three_or_four
Boltzmann.Molecule.RawIncidence.toySigma_initial
Boltzmann.Molecule.RawIncidence.toyBondGraphEdge
Boltzmann.Molecule.RawIncidence.toyBondGraphEdge_injective
Boltzmann.Molecule.RawIncidence.toyBondGraphEdge_surjective
Boltzmann.Molecule.RawIncidence.toy_bondEdges_card_eq_graph_edges
Boltzmann.Molecule.RawIncidence.toy_bondGraph_connected
Boltzmann.Molecule.RawIncidence.toy_bond_count_tree_criterion
Boltzmann.Molecule.RawIncidence.toy_full_iff_initialThree_card_zero
Boltzmann.Molecule.RawIncidence.toyUp_countTwo_zero_of_countThirtyThree_zero
Boltzmann.Molecule.RawIncidence.toyUp_countThirtyThree_zero_iff
Boltzmann.Molecule.RawIncidence.toyUp_thirtyThree_pos_of_cycle_or_two_degreeThree
Boltzmann.Molecule.RawIncidence.toyUp_tree_outputs_three_or_four
```

### ToyUpSigma.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpSigma.lean) | SHA256: `c09640ad2ca54e543b3fa954cbd72a8cecaf9838e56d7adca677e58bbcf0e942`

```text
Boltzmann.Molecule.RawIncidence.toyLiveEdges
Boltzmann.Molecule.RawIncidence.mem_toyLiveEdges
Boltzmann.Molecule.RawIncidence.toy_portForm_ne_fixed_iff
Boltzmann.Molecule.RawIncidence.toyLiveEdges_erase
Boltzmann.Molecule.RawIncidence.toy_nonFixedPortEdges_subset_live
Boltzmann.Molecule.RawIncidence.toyLiveEdges_card_erase_add_degree
Boltzmann.Molecule.RawIncidence.toySigma
Boltzmann.Molecule.RawIncidence.toySigma_erase
Boltzmann.Molecule.RawIncidence.toySigma_empty
Boltzmann.Molecule.RawIncidence.toyUpStep_remaining_eq_sdiff
Boltzmann.Molecule.RawIncidence.toyUpStep_cut_subset
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_thirtyThreeA
Boltzmann.Molecule.RawIncidence.toyUpStep_sigma
Boltzmann.Molecule.RawIncidence.ToyUpRun.sigma_conservation
Boltzmann.Molecule.RawIncidence.toyUp_complete_sigma_identity
```

