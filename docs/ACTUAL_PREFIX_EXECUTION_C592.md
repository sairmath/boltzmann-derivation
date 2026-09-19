# C592: Actual prefix laws and flat component execution

Baseline: verified/pushed C591 `fa74ccb43676fa9306ae417d76d1b82ae9e5dd51`.
Locked source: Definition8.16/(8.7), Remark8.17 and the Proposition8.18
induction, printed p74, in the complete pp68--75 context. PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The original page was visually checked: free components precede fixed
components, so free integrals are outermost and fixed integrals innermost.

## Exact dependency removal

The new flat executor is defined by successive actual terminal-coordinate
updates, not by the already assembled recursive evaluator. It equals that
recursive evaluator for EVERY initial terminal tuple and arbitrary joint Q.
Its order is the existing terminalEquivFin enumeration, with every actual
complete component, including isolated empty edges. No independent product
across cuts, operator permutation, unit mass or source-alignment premise is
introduced. Local laws use the actual copied/inherited fixed parameters.

The proof reproduces the page74 block induction. The leaf identity shows
that the complete finite enumeration actually overwrites all initial
coordinates. At a cut the literal free block is followed by the literal
fixed block. The fixed continuation uses THAT SAME completed free tuple
through the actual inverse free chart and anchored boundary. The original
external fixed tuple and entire Q are retained. The algebraic equality
requires only pointwise-finite profiles for the existing local kernels;
it needs neither measurable Q nor positive epsilon nor all-C.

The separate original-source corollary uses precisely the already proved
all-C source law, positive epsilon, measurable pointwise-finite profiles
and measurable Q. In particular, the local kernel construction's formal
behavior for nonmeasurable profiles is not identified with the printed
ordinary density: that density readback explicitly requires measurability.

## Source map

All twelve modules are under `Boltzmann/Molecule/` with prefix `Definition818`.

- `ActualTerminalBoundaryMeasurability`: joint measurability of the literal
  original-fixed/terminal-coordinate boundary recursion.
- `ActualTerminalPrefixBoundary`: measurable descent to strictly earlier
  terminal ranks, exact restriction readback and independence of ANY
  extension. Auxiliary zero extension is not physical sampling.
- `ActualTerminalLocalLaws`: inherited presentations/profiles, actual
  normalized local kernels, density formulas and exact leaf product law.
- `ActualTerminalPrefixCutChart`: exact free-prefix and all-free-times-
  fixed-prefix charts, with SAME-free-tuple boundary readbacks.
- `FiniteDependentUpdateIntegral`: coordinate-update kernels, derived
  continuation measurability, direct nested-integral identity and ordered
  append composition; even infinite or nonunit mass is preserved.
- `ActualTerminalPrefixKernel`: actual prefix laws and their full-state
  restrictions, exact local fibers and prefix agreement of measures.
- `ActualTerminalExecutionOrder`: complete duplicate-free existing order
  and literal free-list followed by fixed-list decomposition.
- `ActualTerminalOrderedExecution`: the direct flat executor, its
  measurability, cut blocks and actual child one-step laws.
- `FiniteIndependentUpdateIntegral`: same-order leaf update/integral
  identity with retained external parameter and arbitrary initial tuple.
- `ActualTerminalExecutionBlocks`: actual free/fixed child execution
  transports, retaining the complete held sibling and original joint Q.
- `ActualTerminalLeafExecution`: the literal complete-component leaf law.
- `ActualFlatExecutionEquality`: the actual tree induction and qualified
  original normalized source integral corollary.

## Boundaries and next dependency

This closes the ordinary-profile flat-versus-recursive representation gap
recorded at C591. It does not supply the native mixed-fixed singular cut
law, general C/O source correspondence, physical Q convergence, unrestricted
Delta, deletion/splitting chain or full Proposition8.18. Coordinate-prefix
causality still differs from a literal earlier terminal free-edge/bond
witness in Remark8.17. The singleton-lowest-C printed-bottom correspondence
is also separate; no implemented anchor is silently identified with it.
Section6 P6.1--P6.3 genuinely depend on later chapters. Sections3--5, new
BFK and Sections12--15 retain their external proof owners.

## Verification

Twelve modules, 2238 lines, 77 public declarations and eight excluded private
helpers. Each exact scratch source passed `--trust=0 -DwarningAsError=true
-DautoImplicit=false`; the last induction passed in19.706s. Failed scratch
elaboration/heartbeat attempts remain recorded and are not counted as passes.
Production transport changes only imports and explanatory comments.
[Source freeze](ACTUAL_PREFIX_EXECUTION_C592_SHA256.txt) and
[exact transport/receipts](ACTUAL_PREFIX_EXECUTION_C592_TRANSPORT.json) record
the identities. Registries contain each public name once:4032 imports,
30677 blueprint entries and28525 audit entries. Prior production sources
and the protected main work-split edit remain unchanged.

Production session3949 completed with actual exit0: build197.707s and
all fourteen actual-path strict checks296.780s (twelve sources, umbrella,
audit). Root receipt/compiler/hash/standard-axiom QA passed on index
`d209855f92e0c1d7e22a89c50cb44d8b332bbac0`. Strict source and umbrella logs
are empty; all77 added public names use only standard Lean axioms.
Only these five English evidence ledgers change after that strict tree.
The unchanged final full verification must still pass on the stable final
intended index before checkpointing; its actual receipt belongs to the
commit message, not a prospective success claim here.
