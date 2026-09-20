# C697: Full native equator incidence measure equality

## Locked paper and exact scope

Authority: arXiv:2408.07818v3, SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
P9.3(2), Case3, printed78--83, especially the native equator formula
between (9.44) and (9.45) on printed82. The complete surrounding proof
and original formula were reread. C697 extends C696's compact-annular
paired-test equality to the independently defined actual incidence
measures and hence to arbitrary measurable ENNReal paired tests.
It is not a prescribed physical boundary law or unrestricted Delta.

## Exact proof chain

1. [Actual left measure](../Boltzmann/HardSphere/NativeZeroOffsetLeftMeasure.lean)
   maps native sphere times one fixed intrinsic perpendicular volume
   by the actual measurable reflection. Its test formula is literal
   native perpendicular integration. Compact preimages lie in native
   sphere times a closed ball by exact norm preservation. The actual
   zero-velocity fiber is null under d>=2 by the native radius-zero
   ball formula, not by an assumption on the perpendicular sphere.
2. [Genuine annular extension](../Boltzmann/HardSphere/PuncturedCompactAnnularExtension.lean)
   extends each nonnegative compact continuous test on the open
   nonzero-velocity paired space by zero. Compact support excludes
   zero velocity, giving a positive vanishing radius. No ambient
   representative or radius bound is assumed.
3. [Actual right measure](../Boltzmann/HardSphere/NativeZeroOffsetRightMeasure.lean)
   maps inverse-radius weighted ambient volume times the native
   reference perpendicular sphere by the actual reflected embedding.
   The exact test formula retains the same paired observable. Compact
   punctured sets have finite mass using their actual lower and upper
   radii. The zero fiber is null because its actual density is zero.
4. [Punctured equality](../Boltzmann/HardSphere/NativePuncturedEquatorMeasure.lean)
   derives compact finiteness, local finiteness and regularity of both
   literal subtype comaps. Genuine extensions and the proved C696
   identity give compact-test equality. Both real compact-test L1
   facts are proved before regular-measure extensionality is used.
5. [Full equality and general tests](../Boltzmann/HardSphere/NativeEquatorMeasureIdentity.lean)
   maps the equal subtype comaps to equal restrictions, then removes
   each restriction using its own proved null complement. Applying
   the two exact pushforward formulas yields arbitrary measurable
   nonnegative paired-test reciprocity, including infinite values.

The final equality has only d>=2 and a reference unit normal as geometric
inputs. No compactness, annular gap, finite mass, L1, regularity, profile
measurability, test identity or source law is supplied. Native sphere
normalizations, inverse radius and coefficient one are retained. In
dimension two the perpendicular sphere is the genuine atomic S0.
Equality on a support is never used to identify measures by itself.

## Inventory and verification

Five modules,620 production lines,14 explicit public declarations and1
private helper. All publics are registered exactly once; the private is
excluded. [Freeze](NATIVE_EQUATOR_MEASURE_C697_SHA256.txt) and
[transport](NATIVE_EQUATOR_MEASURE_C697_TRANSPORT.json) record exact sources,
imports, declaration inventories and current successful scratch receipts.
Promotion changes only imports and removes the UNCOMPILED status line.

All five exact-current scratch checks completed actual0 with
trust0/warningAsError/autoImplicitfalse and empty logs:
1305/17.955s,1306/16.461s,1307/27.562s,1308/19.319s,1309/18.218s.
Earlier preserved failures involved explicit composition measurability,
the correct SphereMeasure import, native subtype norm annotations, a
deprecated monotonicity lemma, pair-eta/beta elaboration, explicit
subtype-comap measure/test arguments, and one global API namespace.
The source proofs and exact proof-only repairs were fully reviewed;
no failed parent batch is represented as an overall successful batch.

Production73029 completed actual0: build102.23s and all7 actual-path
strict checks121.573s (five sources, umbrella, audit).
Source and umbrella logs are empty. All14 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `d8acc95958d7a03bbe2f0a4a438f979ff3fe8b1e`.
Completion SHA256: `7df030b2890067e886dc9a19fee4f936c1dcf46a489cd8db6933598b0b36b4b8`.
Results SHA256: `0ae1a24c66fb9d43f6603a5f8b98e10293b81875d578754a0b055ec02863f3d5`.
Strict-results SHA256: `f283d48c80df3e5c7914c5bcaa848b62a15d4ad67f6da2962f1a9f659314d6fc`.
Environment SHA256: `c7f23fe2f45d2153af3e8493d7681fd5d6748f12da78c61c0fa4c04a1cbd8638`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C697 completed full gate, commit or push is claimed yet.

## Remaining dependency

Apply this genuine measure identity to the actual contact-surface and
whole original nonserial C/C source with the complete observable retained.
The physical prescribed-boundary correspondence and close-to-identity
Jacobian argument in Case3 remain separate. FullP9.3/P9.7/Section6 and
unrestricted Delta remain; no independent first-eight closure is claimed.
External Sections3--5/12--15, newBFK and Fable ownership are unchanged.
