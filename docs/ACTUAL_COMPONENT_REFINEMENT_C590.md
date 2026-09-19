# C590: Actual complete-component refinement of cut-tree leaves

Baseline: `b231acb738bd1c0458fb8ef85f8bb237b192ba14` (verified/pushed C589).
The source authority is locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Root and independent review read the complete pp68--75 context, including
Definition8.16, equation(8.7), and the proof of Proposition8.18; the relevant
formulas and pp72--74 figures were visually checked with the PDF workflow.
This milestone supplies exact ordinary finite-profile steps, not the full
singular physical operation identity.

## Proved dependency removal

Every actual cut-tree leaf is refined into ALL its canonical singleton
complete components. Literal atom/edge/star equivalences recover the
original carriers, including isolated empty edges and components with no
atoms. They prove the integer-exponent normalization sum, the product of
the original real epsilon factors, and ordinary associated-volume
preservation. Fixed nonempty ends remain parameters of either orientation;
their values are restricted from the SAME original fixed tuple.

The actual component presentations preserve their original four-port order,
times, residuals and incoming flux. Thus the original density is proved to
be the product of the independently defined component densities. Finite
dependent Tonelli gives an equality of measures, not an inference from
support. Pointwise finite measurable profiles give sigma-finite factor
measures; finite total mass or finite integrals are not required. Positive
epsilon is retained for the normalized nonnegative measure theorem.

The independently normalized component measures are substituted at EACH
literal tree leaf. Internal cut nodes retain the existing dependent
free-outer/fixed-inner composition and copied-boundary readers. Inherited
fixed tuples can depend on earlier free outputs. The full joint Q remains
unchanged and need not be a product of component tests. Equality of the
refined recursion with the previously constructed normalized recursion is
proved structurally; its equality with the original source still requires
all-C input.

Within each leaf, every exact enumeration of its actual components gives
ordered iterated integration of that same joint Q. Separately, the actual
terminal carrier of the cut tree is finite and ordered free-before-fixed,
with exact singleton terminal data and well-formedness. This structural
global enumeration is NOT yet connected to a single flattened dependent
global evaluator. No interchange of dependent child kernels is asserted.

## Source map

- [Carrier partition](../Boltzmann/Molecule/Definition818ActualComponentCarrierPartition.lean),
  [normalization](../Boltzmann/Molecule/Definition818ActualComponentNormalization.lean),
  [phase/time charts](../Boltzmann/Molecule/Definition818ActualComponentCoordinates.lean),
  and [component charts and volume](../Boltzmann/Molecule/Definition818ActualComponentProductCoordinates.lean)
  implement the actual complete-component partition used in Definition8.16.
- [Literal densities](../Boltzmann/Molecule/Definition818ActualComponentProfileDensity.lean),
  [finite product densities](../Boltzmann/Molecule/Definition818FinitePiDensity.lean),
  [measure transport](../Boltzmann/Molecule/Definition818ActualComponentProfileMeasure.lean),
  and [normalized transport](../Boltzmann/Molecule/Definition818ActualComponentNormalizedMeasure.lean)
  prove the ordinary finite-profile measure part with the original (7.6) factors.
- [Leaf kernel](../Boltzmann/Molecule/Definition818ActualComponentLeafKernel.lean) and
  [actual recursive refinement](../Boltzmann/Molecule/Definition818ActualComponentRefinedCutTree.lean)
  preserve the dependent order in the induction towards (8.7).
- [Terminal order](../Boltzmann/Molecule/Definition818ActualCutTreeFinalComponentOrder.lean),
  [finite ordered joint integration](../Boltzmann/Molecule/Definition818FiniteOrderedJointIntegral.lean),
  and [ordered leaf integral](../Boltzmann/Molecule/Definition818ActualComponentOrderedLeafIntegral.lean)
  supply global structural ordering and local ordered evaluation, not their
  yet-unproved flattened dependent global identification.

## Verification and remaining boundary

The 13 modules contain 1862 lines, 81 explicit public declarations and seven
excluded private helpers. All current scratch source hashes passed actual
strict compilation. Production transport changes only import names and
scratch-status/comment references. The public names are registered exactly
once in each registry, including the named terminal-component Fintype
instance. Prior production sources and the protected main work-split edit
remain unchanged. Counts: 4017 imports, 30580 blueprint, 28428 audit entries.

[Source freeze](ACTUAL_COMPONENT_REFINEMENT_C590_SHA256.txt) and
[exact transport/scratch receipts](ACTUAL_COMPONENT_REFINEMENT_C590_TRANSPORT.json)
record the source identity. Production build actually exited zero in
174.514s; all 15 actual-path strict checks actually exited zero in271.584s,
using `--trust=0`, `-DwarningAsError=true`, and `-DautoImplicit=false`.
Root exact receipt/compiler/axiom QA passed on tree
`dd644b41da7dbf28c842066b6271d57b3b7bac18`. The successful build log has
SHA256 `c47960d27b7118c1ff644b307ba9dbcce68d616aca41caa6f7357cd7611f9a56`.
Only five evidence documents change after that strict source freeze.
The final unchanged full-gate receipt belongs to the commit message and
must pass on the stable final index before commit or push. Failed scratch
elaboration attempts remain in ignored evidence, not counted as passes.

Remaining: the single globally ordered dependent evaluator, native
mixed-fixed singular composition, general C/O source identity, physical
Q convergence, unrestricted Delta, and full Proposition8.18. There is no
leafwise limit interchange or linked-source disjoint-union reconstruction
claim. Initial-link couplings may remain in Q. Section7's original
prescribed-history acceptance is a concrete Section3-owned dependency;
its existing associated head/tail recursion is not being repeated. Section6
P6.1--P6.3 still depend on later chapters. Sections3--5, new BFK work and
Sections12--15 retain external proof ownership; no whole-section closure
is claimed.
