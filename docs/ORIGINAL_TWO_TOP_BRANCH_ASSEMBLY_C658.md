# C658: Original two-top branch assembly and signed cases

## Paper source and unchanged geometry

Authority: Deng--Hani--Ma, arXiv:2408.07818v3, Proposition9.3(1),
complete printed78--79: literal (9.22), integral (9.26), contact (9.29)
and the final distinct-layer paragraph. The original source is supplied
by the published C655/C656 representation theorems for Definition7.3/(7.4),
printed64--65. Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

The analytic consumers use two distinct exhaustive original atoms,
no empty edges, unique bond F.bottom1=G.top0, original fixed F.top0/G.top1,
F=C and either C or O for G. The SAME complete Q, actual retained-top
source and supplied original fixed tuple are preserved. There is no
global time-domain reversal, fixed-end retagging or arbitrary source.
Bounds on Q are pointwise, not an ambient essential bound traced to a
singular measure without proof.

## Five theorem-facing results

1. `Definition93OriginalTwoTopSmallAxisGain`: d>=2, 0<epsilon<=1,
   upsilon in [0,1/3], R>=0, measurable nonnegative Q<=B for arbitrary
   ENNReal B. Nonzero Q has original D, F.top1 speed<=R, strict raw
   endpoint axis <epsilon^(1-upsilon)/2 and literal original9.22.
   The explicit branch condition is
   `2*max(1,T)*norm(vF-vG)<epsilon^(1-upsilon)`, with
   `T=max(1,ellHi)*tau`. The actual source proves second contact and
   `delta=(3+T)*epsilon^(1-2*upsilon)`. Native cylinder volume gives
   normalized source <=
   `c*ofReal(epsilon^upsilon)*sphereMass*ofReal(2R)*ofReal(2*(3+T))^(d-1)*ofReal(tau)`,
   `c=ofReal(norm(vF)+R)*B`. No bottom1/fixed-speed box is assumed.
   The full transverse coefficient is factored out before reducing the
   pure epsilon power; delta itself need not be at most one.
2. `Definition93OriginalTwoTopDistinctLayerSignedGain`: measurable real Q,
   pointwise abs(Q)<=B, original D and F.top1 speed<=R, distinct layers
   and abs(original clock gap)<=delta for every real delta. The prior
   exact native bound on ofReal(abs Q) has finite coefficient
   `c*(sphereMass*volume(closedBall(0,R)))*ofReal(delta)`.
   This proves actual raw-source L1 and the signed normalized bound by
   its toReal. No L1 or extra contact premise is used; nonpositive delta
   keeps the native ofReal totalization.
3. `Definition93OriginalTwoTopBranchAssembly`: for finite real B,R>=0,
   d>=2, 0<epsilon<=1 and 0<upsilon<=1/3, original D, F.top1/F.bottom1
   speed boxes and original9.22 suffice. Split fixed endpoint speed
   globally at kappa=2*max(1,T); high speed uses C657 on all Q.
   Otherwise measurable raw-axis indicators partition Q pointwise into
   half-axis and small-axis tests. The exact common bound is
   `g*(Khigh+Khalf+Ksmall)`, with `g=ofReal(epsilon^upsilon)` and each
   coefficient exactly the corresponding C657/C658 native coefficient.
   Kappa stays only in the high-speed near/shell terms. No branch or
   equality-cutoff premise is supplied to the assembled theorem.
4. `Definition93OriginalTwoTopSignedCasesGain`: a measurable real test,
   the original D/two speed boxes, pointwise abs(Q)<=B and the paper's
   disjunction (distinct original layers OR original9.22 on its support)
   imply genuine raw L1 and the signed normalized bound
   `(g*(Khigh+Khalf+Ksmall+Kshort)).toReal`, `Kshort=c*W`,
   `c=ofReal(norm(vF)+R)*ofReal(B)`, `W=sphereMass*volume(closedBall(0,R))`.
   Under distinct layers, partition ofReal(abs Q) by the ORIGINAL gap
   at epsilon^upsilon. The long side satisfies9.22; its strict complement
   uses one short window. Each native coefficient is finite, and the
   positive original zpow factor implies raw L1 before the signed bound.
5. `Definition93OriginalTwoTopFixedSpeedReadback`: if the actual real
   integral is nonzero and original Q support bounds the two literal
   fixed endpoint speeds, one frequently-Q-nonzero state also satisfies
   the actual kernel's simultaneous fixed-top readback. It bounds both
   supplied fixed phases. This necessary implication requires no L1,
   measurability, source-mass bound, atom kind, dimension/radius positivity,
   bond or exhaustiveness premise. It does not replace all-edge support
   by the unrelated F.top1/F.bottom1 speed boxes.

## Verification and exact promotion

Five modules1291lines5public4private. All current-hash scratch checks
passed --trust=0 -DwarningAsError=true -DautoImplicit=false with empty logs.
Root and independent full source/API and minimal repair reviews PASS.
The only repairs removed an already-closed-goal rfl, made ENNReal order
proofs explicit, and exposed the literal gap comparison before applying
its strict complement. No hypothesis or conclusion was weakened.
Failed receipts remain retained. Public declarations are registered once;
private helpers are excluded. [Transport](ORIGINAL_TWO_TOP_BRANCH_ASSEMBLY_C658_TRANSPORT.json)
records exact import/status-only promotion and the actual successful
scratch receipts; [freeze](ORIGINAL_TWO_TOP_BRANCH_ASSEMBLY_C658_SHA256.txt)
pins production bytes.
Production82785 completed actual0: build101.139s and all7 actual-path
strict checks173.389s (five sources, umbrella, audit).
Source and umbrella logs are empty. All5 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `2298981e3dcdac9886026d8ebc27b1ac5e936c51`.
Completion SHA256: `d85b235df02f64a2f8959760f8e1a15c26de1551e9def05945fec9701a50a204`.
Results SHA256: `3379dc2b7c0a867550cceb19ec0520003cb898b9923160250da2ed7c2c863c8c`.
Strict-results SHA256: `a88ee6e288648bd93173afd702952a1232b13c2cb5cf0b5d78047f58101fc319`.
Environment SHA256: `301a801d84266db6f2c07615ee9a1bb372bc4d63e9b5d385264dfa4fbd34dbdc`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents and one exact scope-wording
clarification in transport change before the final gate. The clarification
distinguishes the small-axis branch's explicit low-speed condition from
the assembled endpoints, which discharge it. Root QA pins the strict/current
transport JSON to that exact replacement only. Proofs, registries, imports,
source freeze and all transport receipts remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C658 completed full gate, commit or push is claimed yet.

## Residual scope

This closes the raw-test analytic branch assembly for this original
F=C/Gany fixed-top geometry, not all Proposition9.3(1). Uniform logarithmic
constants and signed RN/essential-bound conclusions still require their
exact consumers; other configurations and orientations, physical test
and prescribed event correspondence, unrestricted Delta, fullP9.3/P9.7
and Section6 remain separate. Section6 depends on later chapters; no
independent first-eight closure. Sections3--5,12--15,newBFK/counting keep
their existing external ownership. No old proof/gate/dependency/protected
file is changed.
