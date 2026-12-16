module

public import Boltzmann.HardSphere.LayerCutPortEdgeReflectionBasics
public import Boltzmann.HardSphere.LayerCutOriginalBondRoles
public import Boltzmann.HardSphere.LayerCutPortEdgeKernel

/-!
# Complete reverse kernel for the actual cut-candidate port-edge map

Same-piece edge identity is reflected through the exact cut names. In
different pieces the two original ports are distinct, so actual original
arity forces a bond. Its unique side fibers and the actual atom layers
give the correctly ordered parent and child. The complete original path
constructs the actual compression run; its two selected role ports are
then identified with the supplied ports by the original side fibers.

Together with the proved forward kernel, this is an exact pointwise iff
for ALL actual candidate ports. No full edge equivalence, raw isomorphism,
label comparison, end-status inference from counts, or kernel premise is
assumed. Source: Definition 3.1, pages 25--27, and (5.87)--(5.88), pages
57--58, with the literal atom-induced cut convention of Definition 8.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

private theorem globalPortEdge_eq_of_original_bond_sides
    (parentPort childPort : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative))
    (pieces : parentPort.1 ≠ childPort.1)
    (same : M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative parentPort) =
      M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative childPort))
    (form : M.data.incidence.edgeForm
      (M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative parentPort)) = .bond)
    (parentSide : M.data.incidence.portSide
      (layerCutTaggedPortEquiv parameters ell M representative parentPort) = .bottom)
    (childSide : M.data.incidence.portSide
      (layerCutTaggedPortEquiv parameters ell M representative childPort) = .top) :
    equation588GlobalPortEdge parentPort = equation588GlobalPortEdge childPort := by
  let portEquiv := layerCutTaggedPortEquiv parameters ell M representative
  let edge := M.data.incidence.portEdge (portEquiv parentPort)
  let parent := M.data.incidence.portAtom (portEquiv parentPort)
  let child := M.data.incidence.portAtom (portEquiv childPort)
  have via : M.data.incidence.ParentVia edge parent child :=
    ⟨form, (M.data.incidence.edgeAtAtomOnSide_iff parent .bottom edge).mpr
      ⟨portEquiv parentPort, rfl, parentSide, rfl⟩,
      (M.data.incidence.edgeAtAtomOnSide_iff child .top edge).mpr
      ⟨portEquiv childPort, rfl, childSide, same.symm⟩⟩
  have parentLayer : (M.data.layers.atomLayer parent).1 = parentPort.1.1 :=
    congrArg Subtype.val (layerCutTaggedPortEquiv_atomLayer
      parameters ell M representative parentPort)
  have childLayer : (M.data.layers.atomLayer child).1 = childPort.1.1 :=
    congrArg Subtype.val (layerCutTaggedPortEquiv_atomLayer
      parameters ell M representative childPort)
  have ordered : (M.data.layers.atomLayer child).1 < (M.data.layers.atomLayer parent).1 := by
    have monotone := M.wellFormed.parentLayersMonotone ⟨edge, via⟩
    have different : (M.data.layers.atomLayer parent).1 ≠ (M.data.layers.atomLayer child).1 := by
      intro equal
      exact pieces (Subtype.ext (parentLayer.symm.trans (equal.trans childLayer)))
    omega
  obtain ⟨run, _, _, roleEdges⟩ := layerCutOriginalBond_exists_compression_role_edges
    parameters ell M representative edge parent child via ordered
  let owner := (layerCutPushoutLineEquivOriginalLine parameters ell M representative).symm
    (M.data.incidence.lineOfEdge edge)
  let bond : Equation588GlobalCompressionBond
      (layerCutExactRegularSequence parameters ell M representative) :=
    ⟨owner, equation588CompressionToMaximalEmptyGap
      (layerCutExactRegularSequence parameters ell M representative) owner run⟩
  have runEqual : equation588GlobalCompressionBondRun bond = run :=
    (equation588MaximalEmptyGapEquivCompression
      (layerCutExactRegularSequence parameters ell M representative) owner).apply_symm_apply run
  have globalRoleEdges : ∀ role : Equation588MatchedEndRoleTag,
      M.data.incidence.portEdge (portEquiv (equation588GlobalCompressionBoundaryPort (bond, role))) = edge := by
    intro role
    change M.data.incidence.portEdge (portEquiv
      (equation588MaximalEmptyRunCompressionPortByRole (equation588GlobalCompressionBondRun bond) role)) = edge
    rw [runEqual]
    exact roleEdges role
  have parentEqual : parentPort = equation588GlobalCompressionBoundaryPort (bond, .rightBottom) := by
    apply portEquiv.injective
    apply M.data.incidence.bond_ports_eq_of_edge_side M.wellFormed.bondOrientation
      edge form _ _ rfl (globalRoleEdges .rightBottom)
    change M.data.incidence.portSide _ = M.data.incidence.portSide
      (layerCutTaggedPortEquiv parameters ell M representative _)
    rw [layerCutTaggedPortEquiv_side parameters ell M representative
      (equation588GlobalCompressionBoundaryPort (bond, .rightBottom)),
      equation588GlobalCompressionBoundaryPort_side]
    exact parentSide
  have childEqual : childPort = equation588GlobalCompressionBoundaryPort (bond, .leftTop) := by
    apply portEquiv.injective
    apply M.data.incidence.bond_ports_eq_of_edge_side M.wellFormed.bondOrientation
      edge form _ _ same.symm (globalRoleEdges .leftTop)
    change M.data.incidence.portSide _ = M.data.incidence.portSide
      (layerCutTaggedPortEquiv parameters ell M representative _)
    rw [layerCutTaggedPortEquiv_side parameters ell M representative
      (equation588GlobalCompressionBoundaryPort (bond, .leftTop)),
      equation588GlobalCompressionBoundaryPort_side]
    exact childSide
  rw [parentEqual, childEqual, equation588GlobalPortEdge_boundaryPort,
    equation588GlobalPortEdge_boundaryPort]

/-- Exact original edge identity forces exact global target identity for
any two actual tagged ports, including different physical pieces. -/
theorem layerCutOriginalPortEdge_eq_implies_globalPortEdge_eq
    (first second : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative))
    (same : M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative first) =
      M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative second)) :
    equation588GlobalPortEdge first = equation588GlobalPortEdge second := by
  by_cases pieces : first.1 = second.1
  · exact layerCutGlobalPortEdge_eq_of_same_piece_originalEdge
      parameters ell M representative first second pieces same
  · have distinct : layerCutTaggedPortEquiv parameters ell M representative first ≠
        layerCutTaggedPortEquiv parameters ell M representative second := by
      intro equal
      exact pieces (congrArg Sigma.fst ((layerCutTaggedPortEquiv parameters ell M representative).injective equal))
    have form := M.data.incidence.edgeForm_bond_of_distinct_ports
      M.wellFormed.nonemptyEndsHaveOnePort M.wellFormed.emptyEndsHaveNoPorts _ _ distinct same
    have sideDifferent : M.data.incidence.portSide (layerCutTaggedPortEquiv parameters ell M representative first) ≠
        M.data.incidence.portSide (layerCutTaggedPortEquiv parameters ell M representative second) := by
      intro equal
      exact distinct (M.data.incidence.bond_ports_eq_of_edge_side M.wellFormed.bondOrientation
        _ form _ _ rfl same.symm equal)
    cases firstSide : M.data.incidence.portSide (layerCutTaggedPortEquiv parameters ell M representative first) <;>
      cases secondSide : M.data.incidence.portSide (layerCutTaggedPortEquiv parameters ell M representative second)
    · exact False.elim (sideDifferent (firstSide.trans secondSide.symm))
    · exact globalPortEdge_eq_of_original_bond_sides parameters ell M representative
        first second pieces same form firstSide secondSide
    · apply Eq.symm
      exact globalPortEdge_eq_of_original_bond_sides parameters ell M representative
        second first (Ne.symm pieces) same.symm (by simpa only [same] using form) secondSide firstSide
    · exact False.elim (sideDifferent (firstSide.trans secondSide.symm))

/-- The complete exact kernel on mathematical tagged ports. -/
theorem layerCutGlobalPortEdge_eq_iff_originalPortEdge_eq
    (first second : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative)) :
    equation588GlobalPortEdge first = equation588GlobalPortEdge second ↔
      M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative first) =
        M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative second) :=
  ⟨layerCutGlobalPortEdge_eq_implies_originalPortEdge_eq parameters ell M representative first second,
    layerCutOriginalPortEdge_eq_implies_globalPortEdge_eq parameters ell M representative first second⟩

/-- Original edge equality reflects to ALL actual finite candidate ports. -/
theorem layerCutOriginalPortEdge_eq_implies_candidatePortEdge_eq
    (first second : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port)
    (same : M.data.incidence.portEdge (layerCutCandidateRawPortEquiv parameters ell M representative first) =
      M.data.incidence.portEdge (layerCutCandidateRawPortEquiv parameters ell M representative second)) :
    (equation588CandidateRawIncidence (layerCutExactRegularSequence parameters ell M representative)).portEdge first =
      (equation588CandidateRawIncidence (layerCutExactRegularSequence parameters ell M representative)).portEdge second := by
  obtain ⟨firstTagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective first
  obtain ⟨secondTagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective second
  rw [layerCutCandidateRawPortEquiv_identity, layerCutCandidateRawPortEquiv_identity] at same
  rw [equation588CandidateRawIncidence_portEdge_naming, equation588CandidateRawIncidence_portEdge_naming]
  exact congrArg (equation588GlobalEdgeSlotEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative))
      (layerCutOriginalPortEdge_eq_implies_globalPortEdge_eq
        parameters ell M representative firstTagged secondTagged same)

/-- The full finite candidate port-edge kernel is exactly the original
one through the complete actual port equivalence. -/
theorem layerCutCandidate_portEdge_eq_iff_originalPortEdge_eq
    (first second : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port) :
    (equation588CandidateRawIncidence (layerCutExactRegularSequence parameters ell M representative)).portEdge first =
        (equation588CandidateRawIncidence (layerCutExactRegularSequence parameters ell M representative)).portEdge second ↔
      M.data.incidence.portEdge (layerCutCandidateRawPortEquiv parameters ell M representative first) =
        M.data.incidence.portEdge (layerCutCandidateRawPortEquiv parameters ell M representative second) :=
  ⟨layerCutCandidate_portEdge_eq_implies_originalPortEdge_eq parameters ell M representative first second,
    layerCutOriginalPortEdge_eq_implies_candidatePortEdge_eq parameters ell M representative first second⟩

end
end Boltzmann.HardSphere
