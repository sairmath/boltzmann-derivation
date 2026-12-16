module

public import Boltzmann.Molecule.Section10.ErrorTopSourceBounds
public import Boltzmann.HardSphere.RootedPenroseRetainedRepresentative

/-!
# Section 10 bounds on the actual retained error output

Locked source: arXiv:2408.07818v3, Definition 5.7(3b), page 41;
Proposition 5.10's Case 2 construction, pages 43--47; Definition 5.11,
page 48; and Proposition 10.4(4), pages 96--97.

The original Penrose retained/re-rooted molecule is used unchanged.
Its complete Definition-5.7 error membership is already constructed from
the bounded base, the supplied creation trace, and the supplied exact
whole-component restriction realization. The canonical one-layer carrier
bridge transfers this to EVERY original Definition-3.20 exact top cluster.
No isomorphism to a desired output and no output cluster bound is assumed.

The creation trace and exact standalone restriction remain existing source
construction inputs. This module does not construct a multi-layer error
assembly or deduce the source construction from bare exact-F-error
membership. It does not change the roots, caps or core molecule data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics Boltzmann.Molecule

noncomputable section

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda Gamma : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-- The actual Case-2 retained output satisfies both cluster bounds in
the original exact layer carrier. The full carrier transport is constructed
from its proved single-layer property, including C-empty clusters. -/
theorem retainedWithExternalRoots_section10_errorTopClusterBounds
    (realization : Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (bounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    (cluster : realization.retainedWithExternalRoots.data.ExactLayerCluster
      realization.retainedWithExternalRoots.data.layers.bounds.top) :
    realization.retainedWithExternalRoots.data.exactLayerClusterParticleNumber
        realization.retainedWithExternalRoots.data.layers.bounds.top cluster ≤ Lambda ∧
      realization.retainedWithExternalRoots.data.exactLayerClusterRecollisionNumber
          realization.retainedWithExternalRoots.wellFormed
          realization.retainedWithExternalRoots.data.layers.bounds.top cluster ≤
        (Gamma : ℤ) :=
  definition57ErrorSource_exactTopClusterBounds
    (realization.retainedWithExternalRoots_isFErrorRepresentative
      two_le_Lambda bounded boundary) cluster

/-- Proposition 10.4(4) for the actual error output of the existing
Penrose construction, using the original recollision number and cap. -/
theorem retainedWithExternalRoots_section10_errorTopRecollision_le
    (realization : Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (bounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    (cluster : realization.retainedWithExternalRoots.data.ExactLayerCluster
      realization.retainedWithExternalRoots.data.layers.bounds.top) :
    realization.retainedWithExternalRoots.data.exactLayerClusterRecollisionNumber
        realization.retainedWithExternalRoots.wellFormed
        realization.retainedWithExternalRoots.data.layers.bounds.top cluster ≤
      (Gamma : ℤ) :=
  (realization.retainedWithExternalRoots_section10_errorTopClusterBounds
    two_le_Lambda bounded boundary cluster).2

end Definition510RetainedDiscardedRestrictionRealization

end

end Boltzmann.HardSphere
