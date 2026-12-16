module

public import Boltzmann.Molecule.Section14RootSegmentRegular
public import Boltzmann.Molecule.Core

/-!
# The actual single-layer molecule in Section 14.3, Point 4

Atoms keep their original physical layers. Every inherited top end keeps
its original finish, including the root sentinel; a newly split top ends
at the original physical layer. All starts equal that same physical layer.
The original T/T-error input has no initial links. Complete core
well-formedness and regularity follow from the proved incidence operation.
The original strict time domain remains part of the input Q; no equality
with the weaker post-split parent domain is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable (source : MoleculeData) (wellFormed : source.WellFormed)
  (root : FixedTopEdge source.incidence)

/-- Read an inherited original finish; newly split top ends have physical finish. -/
def topFinish (edge : (incidence root).Edge) : FinishLayer source.layers.bounds :=
  match (edgeNaming root).symm edge with
  | .inl original => source.layers.finishLayer (source.incidence.lineOfEdge original.val)
  | .inr _ => .physical source.layers.bounds.top

def layers : LayerData (incidence root) where
  bounds := source.layers.bounds
  atomLayer := source.layers.atomLayer
  startLayer _ := source.layers.bounds.bottom
  finishLayer line := topFinish source root
    ((incidence_linePathWellFormed root wellFormed.linePathWellFormed
      wellFormed.parentAcyclic).lineEnds.topEndOf line).val

private def links (noLinks : source.incidence.linkCount = 0) : InitialLinkData (incidence root) where
  linkEnds link := Fin.elim0 (Fin.cast noLinks link.val)

/-- The paper's root-segment operation with actual connected lines and layers. -/
def data (noLinks : source.incidence.linkCount = 0) : MoleculeData where
  incidence := incidence root
  layers := layers source wellFormed root
  links := links source root noLinks

/-- Every implemented molecule-core field is derived on the literal output. -/
theorem data_wellFormed (noLinks : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi) :
    (data source wellFormed root noLinks).WellFormed := by
  have allLe (first second : AtomLayer source.layers.bounds) : first.val ≤ second.val := by
    have lower := second.lower_le
    have upper := first.le_upper
    omega
  refine
    { linePathWellFormed := incidence_linePathWellFormed root
        wellFormed.linePathWellFormed wellFormed.parentAcyclic
      atomsHaveTwoTopPorts := wellFormed.atomsHaveTwoTopPorts
      atomsHaveTwoBottomPorts := wellFormed.atomsHaveTwoBottomPorts
      parentAcyclic := incidence_parentAcyclic root wellFormed.parentAcyclic
      layerWellFormed :=
        { parentLayersMonotone := ?_
          atomsWithinLifespans := ?_ }
      initialLinkWellFormed :=
        { linkEnds_injective := ?_
          ellLo_eq_one := ?_
          endpoints_start_at_one := ?_ } }
  · intro parent child step
    exact wellFormed.parentLayersMonotone (raw_parent_original root parent child step)
  · intro atom line onLine
    refine ⟨allLe _ _, ?_⟩
    change ((layers source wellFormed root).finishLayer line).Contains (source.layers.atomLayer atom)
    cases (layers source wellFormed root).finishLayer line with
    | physical last => exact allLe _ last
    | rootSentinel => trivial
  · intro first second equal
    exact Fin.elim0 (Fin.cast noLinks first.val)
  · intro link
    exact Fin.elim0 (Fin.cast noLinks link.val)
  · intro link
    exact Fin.elim0 (Fin.cast noLinks link.val)

/-- The constructed molecule, rather than a supplied output, is regular. -/
theorem data_isRegular (noLinks : source.incidence.linkCount = 0)
    (uniqueFixed : ∀ edge : source.incidence.Edge,
      source.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1) :
    (data source wellFormed root noLinks).incidence.IsRegular :=
  incidence_isRegular root wellFormed.linePathWellFormed uniqueFixed

theorem data_atomLayer (noLinks : source.incidence.linkCount = 0)
    (atom : source.incidence.Atom) :
    (data source wellFormed root noLinks).layers.atomLayer atom = source.layers.atomLayer atom := rfl

end
end Boltzmann.Molecule.Section14RootSegment
