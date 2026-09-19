# C622: Two-contact affine tube and actual incoming velocity volume

## Authority and exact dependency removed

Locked arXiv:2408.07818v3, Proposition9.3(1), complete printed pages78--79,
including(9.26)--(9.29), was read in full and page79 visually inspected.
PDF SHA256:61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
This milestone derives the affine tube from the actual two contact errors,
then bounds the original incoming-velocity set admitting a second contact.
It does not take a tube or replacement source identity as an assumption.

For the original phases and signed times set

    A = x1 - x7 + t1 * (v1 - v7), w = vj - v7,
    e1 = xj - x1 + t1 * (vj - v1),
    e2 = xj - x7 + t2 * (vj - v7).

The exact identity e2-e1=A+(t2-t1)*w and both contact bounds give normE<=2epsilon.
For A nonzero the two exact Gram identities imply

    norm(w - (inner(A,w)/norm(A)^2)*A) <= 2epsilon*norm(w)/norm(A).

There is no division by the time gap. The corresponding affine line for
u=v1-vj passes through v1-v7 in direction A. This proves the geometric
consequence used after(9.28) directly in the existing Euclidean norm; no
unproved identification with an implementation exterior-power norm is used.

## Source map

- [Two-contact geometry](../Boltzmann/Molecule/Definition93TwoContactAffineTube.lean):
  exact projection Gram square, invariance under adding a multiple of w,
  perpendicular tube and explicit affine comparison point. Both contact
  inequalities and A nonzero remain; epsilon nonnegative is derived.
- [Native nonunit-axis volume](../Boltzmann/HardSphere/NonunitAffineVelocityTubeVolume.lean):
  literal axis normalization and exact projection equality reuse the proved
  native perpendicular cylinder theorem. The integrated velocity and its
  cutoff are unchanged; the bound is ofReal(2R)*ofReal(2delta)^(d-1).
- [Actual incoming consumer](../Boltzmann/Molecule/Definition93ActualIncomingContactTubeVolume.lean):
  first contact is proved from the original angular position
  x2=x1+t1*(v1-v2)-epsilon*omega. The second contact yields radius
  2epsilon*(R+norm(v7))/norm(A), retaining the literal fixed seventh velocity.
  Measure monotonicity bounds all original v2 with norm(v2)<=R admitting
  ANY real second contact time. No measurability of an existential projection
  is needed. This is the legal j=2 branch for either original atom kind.

The [source freeze](TWO_CONTACT_AFFINE_TUBE_C622_SHA256.txt) and
[exact transport](TWO_CONTACT_AFFINE_TUBE_C622_TRANSPORT.json) record all
three modules,306lines,7public declarations and0private declarations.
Every explicit public declaration is registered exactly once in both lists.
Only scratch import/status comments change during production promotion.
Existing proof sources, gate scripts, toolchain and protected work-split are
unchanged. Counts:4151imports/30913blueprint/28761public audit.

## Verification evidence

C621 actually pushed18d96b0226a0136a8bbddf997acb166a70422f44 after production
51.897s/all6strict123.505s, final unchanged full103.493s actual0, all root and
independent QA and exact safe sairmath mainFF/push/readback. Its full log SHA
5ccd093a4a3f904ce0004b5f9d1026e02a0428d9f6aa88de163a9eb283202141.

Current scratch strict checks completed actual0: C88514.066s,
C88614.990s,C88715.588s, all with --trust=0 -DwarningAsError=true
-DautoImplicit=false and exact current source hashes in the transport.
Initial attempts found only an unnecessary sequential-focus tactic,
an unused simp argument and additive-comparison elaboration respectively.
Root repaired proof text only, retaining every statement and premise.
Production build49.779s/all5actual-path strict109.140s completed actual0.
Root and independent full-source/staged/receipt/compiler/axiom QA passed.
All seven new declarations use only standard axioms; first four strict
logs are empty. Stable strict index5096da137d57e3b6e94f43c1957bba8d3e544d5f.
Production receipt SHA256:86abbe95e179c2fc2d96e8f017b3a80be87d7f9240f7c1eaf3c099423e100cad.
Strict receipt SHA256:30a8639f9138315b793dcb22ef2b90643f7ad6e8f7446cbf0bf063089ee99fe7.
Completion SHA256:822bf486e1d0a9d85a1d6e522d2c9e80f37b66e64984349eb5cc37afaae88c44.
Only these evidence/resumption docs change after strict verification;
unchanged stable-index full verification remains required before checkpoint.

## Residual boundary

The axis-zero branch is not removed as a null set. Dimension1 and zero
radii are preserved; positive transverse gain needs dimension at least2.
No angular-sphere or joint normal/perpendicular C volume bound is claimed.
Those branches require the actual angular-degeneracy estimate and dyadic
summation. Native independent mixed-fixed C/O cut identity(9.26), the original
physical/weak indicator, essential-supremum transport, unrestricted Delta,
complete Proposition9.3/9.7 and the real Section6 estimates remain separate.
External Sections3--5/newBFK/Sections12--15/Fable ownership is unchanged.
