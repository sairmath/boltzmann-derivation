module

public import Boltzmann.Molecule.ComponentRestrictionLinkLines
public import Boltzmann.Molecule.ComponentRestrictionBranchPresentation
public import Boltzmann.Molecule.Definition73InputSignIsolation

/-!
# Initial-link distances on actual restricted bottom coordinates

Locked source: arXiv:2408.07818v3, Definition 3.22(2), equation (3.9),
printed pp. 32--33; Definition 7.3 and Remark 7.4, with the bottom-end
input in equation (7.8), printed pp. 64--65.

An actual complete-component restriction decodes each retained target
initial link to its exact original link identity. Its stored bottom-end
and line maps, together with the exact unordered link-line-pair decoder,
show that the two normalized bottom configurations give the same distance.
The source and target normalized labelings are independently chosen: their
evaluation laws read the literal bottom phases, with no coordinate-alignment
premise. The state is arbitrary, and no contact or dynamics is assumed.

The single-link factor consequently agrees when the target inherits the
SAME source link's explicit boundary convention. Both printed branches of
(3.9) include equality, so arbitrary independently selected admissible
factors need not agree there. No such compatibility is inferred. Arbitrary
real epsilon, unordered/diagonal endpoint pairs and empty ends are retained.
This does not assert that crossing links belong to a component or that a
complete physical input, measure or associated operator already factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

noncomputable section

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)

private theorem inverse_bottomEnd_edge (line : target.incidence.Line) :
    (restriction.edgeEquiv.symm
      (restriction.targetWellFormed.lineEndWellFormed.bottomEndOf line).1).1 =
      (restriction.sourceWellFormed.lineEndWellFormed.bottomEndOf
        (restriction.lineEquiv.symm line).1).1 := by
  have mapped := restriction.bottomEndOf_map (restriction.lineEquiv.symm line)
  rw [restriction.lineEquiv.apply_symm_apply] at mapped
  have edgeMapped := congrArg Subtype.val mapped
  rw [restriction.bottomEndEquiv_edge] at edgeMapped
  have decoded := congrArg
    (fun edge => (restriction.edgeEquiv.symm edge).1) edgeMapped
  rw [restriction.edgeEquiv.symm_apply_apply] at decoded
  exact decoded

/-- The exact normalized bottom configurations assign the same physical
distance to a retained link and its literal original link decoder. The
two exhaustive line labelings need not be aligned with one another. -/
theorem initialLinkDistance_normalizedBottom_pullback
    {d : ℕ}
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (link : target.incidence.Link) :
    initialLinkDistance restriction.targetWellFormed targetLabels
        (definition73NormalizedBottomEndConfiguration
          restriction.targetWellFormed.lineEndWellFormed targetLabels
          (restriction.pullbackAllEdgeRealAssociatedState state).1) link =
      initialLinkDistance restriction.sourceWellFormed sourceLabels
        (definition73NormalizedBottomEndConfiguration
          restriction.sourceWellFormed.lineEndWellFormed sourceLabels state.1)
        (restriction.linkEquiv.symm link).1 := by
  unfold initialLinkDistance
  rw [restriction.linkLines_decode]
  generalize target.links.linkLines
    restriction.targetWellFormed.lineEndWellFormed link = pair
  induction pair using Sym2.inductionOn with
  | _ first second =>
      simp only [Sym2.map_mk, particleLinePairDistance_mk,
        NormalizedLineLabeling.toLineLabeling_apply,
        definition73NormalizedBottomEndConfiguration_apply,
        pullbackAllEdgeRealAssociatedState, inverse_bottomEnd_edge]

/-- A retained single-link factor uses precisely the original link's
boundary convention. Equality at distance epsilon therefore preserves the
same selected printed branch, without any positivity assumption on epsilon. -/
theorem initialLinkSingleFactor_normalizedBottom_pullback
    {d : ℕ}
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (boundary : source.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (link : target.incidence.Link) :
    initialLinkSingleFactor restriction.targetWellFormed targetLabels
        (boundary (restriction.linkEquiv.symm link).1) epsilon
        (definition73NormalizedBottomEndConfiguration
          restriction.targetWellFormed.lineEndWellFormed targetLabels
          (restriction.pullbackAllEdgeRealAssociatedState state).1) link =
      initialLinkSingleFactor restriction.sourceWellFormed sourceLabels
        (boundary (restriction.linkEquiv.symm link).1) epsilon
        (definition73NormalizedBottomEndConfiguration
          restriction.sourceWellFormed.lineEndWellFormed sourceLabels state.1)
        (restriction.linkEquiv.symm link).1 := by
  unfold initialLinkSingleFactor
  rw [restriction.initialLinkDistance_normalizedBottom_pullback
    sourceLabels targetLabels state link]

end

end Boltzmann.Molecule.ComponentRestrictionRealization
