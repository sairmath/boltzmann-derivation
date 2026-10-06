module

public import Boltzmann.Molecule.CanonicalCReductionIncidenceIso

/-!
# Full incidence reconstruction with the original links

The existing incidence reconstruction recovers ports and full edge forms
from atom/edge incidence, but its interface assumes empty link carriers.
Here it is reused on private auxiliary data to obtain precisely those
readers. The returned isomorphism is between the ORIGINAL raw incidences
and uses the supplied original link equivalence. No original root, lifespan,
initial link, or endpoint is removed or normalized in the conclusion.

This is raw incidence reconstruction. Layer and initial-link ENDPOINT
compatibility must still be proved when constructing a molecule-data
isomorphism; a link-carrier equivalence alone does not prove them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

private def linkFreeRaw (M : RawIncidence) : RawIncidence :=
  { M with linkCount := 0 }

private def linkFreeWalk {M : RawIncidence} {incoming top : M.Edge}
    {atom : M.Atom} (walk : M.LineTraversal incoming atom top) :
    (linkFreeRaw M).LineTraversal incoming atom top :=
  match walk with
  | .finish serial => .finish serial
  | .step serial parent rest => .step serial parent (linkFreeWalk rest)

private theorem linkFreeWalk_edges {M : RawIncidence} {incoming top : M.Edge}
    {atom : M.Atom} (walk : M.LineTraversal incoming atom top) :
    (linkFreeWalk walk).edges = walk.edges := by
  induction walk with
  | finish => rfl
  | step _ _ _ ih => exact congrArg (_ :: ·) ih

private theorem linkFreeWalk_atoms {M : RawIncidence} {incoming top : M.Edge}
    {atom : M.Atom} (walk : M.LineTraversal incoming atom top) :
    (linkFreeWalk walk).atoms = walk.atoms := by
  induction walk with
  | finish => rfl
  | step _ _ _ ih => exact congrArg (_ :: ·) ih

private def linkFreeData (data : MoleculeData) : MoleculeData where
  incidence := linkFreeRaw data.incidence
  layers := {
    bounds := data.layers.bounds
    atomLayer := data.layers.atomLayer
    startLayer := data.layers.startLayer
    finishLayer := data.layers.finishLayer }
  links := { linkEnds := fun link => (Identity.equivFin link).elim0 }

private theorem linkFreeData_wellFormed {data : MoleculeData}
    (h : data.WellFormed) : (linkFreeData data).WellFormed := by
  let ends : (linkFreeRaw data.incidence).LineEndWellFormed :=
    ⟨h.lineEndWellFormed.bottomEnd_card, h.lineEndWellFormed.topEnd_card⟩
  have paths : ∀ line, (linkFreeRaw data.incidence).FormsOrientedLinePath ends line := by
    intro line
    rcases h.formsOrientedLinePath line with empty | nonempty
    · exact Or.inl empty
    · obtain ⟨bottom, top, atom, walk, edges, atoms, complete⟩ := nonempty
      refine Or.inr ⟨bottom, top, atom, linkFreeWalk walk, ?_, ?_, ?_⟩
      · exact (congrArg List.Nodup (linkFreeWalk_edges walk)).mpr edges
      · exact (congrArg List.Nodup (linkFreeWalk_atoms walk)).mpr atoms
      · exact (congrArg List.toFinset (linkFreeWalk_edges walk)).trans complete
  exact {
    linePathWellFormed := {
      bondOrientation := ⟨h.bondOrientation.bottomPort_card, h.bondOrientation.topPort_card⟩
      nonemptyEndArity := h.nonemptyEndsHaveOnePort
      emptyEndArity := h.emptyEndsHaveNoPorts
      lineEnds := ends
      formsPath := paths }
    atomsHaveTwoTopPorts := h.atomsHaveTwoTopPorts
    atomsHaveTwoBottomPorts := h.atomsHaveTwoBottomPorts
    parentAcyclic := h.parentAcyclic
    layerWellFormed := ⟨h.parentLayersMonotone, h.atomsWithinLifespans⟩
    initialLinkWellFormed := {
      linkEnds_injective := fun link => (Identity.equivFin link).elim0
      ellLo_eq_one := fun link => (Identity.equivFin link).elim0
      endpoints_start_at_one := fun link => (Identity.equivFin link).elim0 } }

/-- Reconstruct ports and full edge forms from exact side incidence, while
retaining an arbitrary specified equivalence of the ORIGINAL link carriers.
The existing no-link reconstruction supplies the incidence proof; its
auxiliary links never replace the links in this result. -/
def fullRawIncidenceIsoOfIncidenceWithLinks {source target : MoleculeData}
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (sourceFull : source.IsFull) (targetFull : target.IsFull)
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (edges : source.incidence.Edge ≃ target.incidence.Edge)
    (lines : source.incidence.Line ≃ target.incidence.Line)
    (links : source.incidence.Link ≃ target.incidence.Link)
    (kinds : ∀ atom, target.incidence.atomKind (atoms atom) = source.incidence.atomKind atom)
    (owners : ∀ edge, target.incidence.lineOfEdge (edges edge) =
      lines (source.incidence.lineOfEdge edge))
    (incident : ∀ atom edge side,
      source.incidence.EdgeAtAtomOnSide atom side edge ↔
      target.incidence.EdgeAtAtomOnSide (atoms atom) side (edges edge)) :
    RawIncidenceIso source.incidence target.incidence := by
  let raw := fullRawIncidenceIsoOfIncidence
    (linkFreeData_wellFormed sourceWF) (linkFreeData_wellFormed targetWF)
    sourceFull targetFull rfl rfl atoms edges lines kinds owners incident
  exact {
    atomEquiv := atoms
    edgeEquiv := edges
    portEquiv := raw.portEquiv
    lineEquiv := lines
    linkEquiv := links
    atomKind_map := kinds
    edgeForm_map := raw.edgeForm_map
    portEdge_map := raw.portEdge_map
    portAtom_map := raw.portAtom_map
    portSide_map := raw.portSide_map
    lineOfEdge_map := owners }

end
end Boltzmann.Molecule
