module

public import Boltzmann.Molecule.Section14CanonicalLastSchedule
public import Boltzmann.Molecule.Section14CanonicalPresentations
public import Boltzmann.Molecule.RetainedTopIsoSource

/-!
# Proposition 14.2: canonical retained-source representative transport

The proved canonical schedules and ordered presentations discharge both
finite alignment obligations of the existing every-input retained-source
isomorphism theorem. The measure and real-integral conclusions use the
actual original all-edge/time map and fixed-edge map, at every supplied
fixed phase tuple. No source equality or integral independence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMoleculeIso

open MeasureTheory RetainedFixedTopDisintegration FixedTopIsoVolume

noncomputable section

variable {source target : LabeledMolecule} {d : ℕ}

/-- The existing regular retained source is covariant at every original
fixed boundary, with both finite alignment conditions proved internally. -/
theorem section14Canonical_retained_map
    (iso : LabeledMoleculeIso source target)
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (current : source.data.incidence.Atom)
    (sourceNoParent : ∀ parent : source.data.incidence.Atom,
      ¬ source.data.incidence.Parent parent current)
    (targetNoParent : ∀ parent : target.data.incidence.Atom,
      ¬ target.data.incidence.Parent parent (iso.dataIso.incidenceIso.atomEquiv current))
    (epsilon : ℝ) (fixed : FixedTopPhase d source.data.incidence) :
    (retainedFixedTopKernel (source.section14CanonicalLastSchedule current sourceNoParent)
      source.wellFormed.linePathWellFormed source.section14CanonicalPresentations epsilon fixed).map
        (iso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d) =
      retainedFixedTopKernel
        (target.section14CanonicalLastSchedule (iso.dataIso.incidenceIso.atomEquiv current) targetNoParent)
        target.wellFormed.linePathWellFormed target.section14CanonicalPresentations epsilon
        (fixedPhaseEquiv iso.dataIso.incidenceIso d fixed) :=
  RetainedTopIsoSource.map_retainedFixedTopKernel_iso iso.dataIso.incidenceIso
    (source.section14CanonicalLastSchedule current sourceNoParent)
    source.wellFormed.linePathWellFormed source.section14CanonicalPresentations
    (target.section14CanonicalLastSchedule (iso.dataIso.incidenceIso.atomEquiv current) targetNoParent)
    target.wellFormed.linePathWellFormed target.section14CanonicalPresentations
    (fun atom => iso.section14CanonicalLastSchedule_index_map root isRoot connected
      current atom sourceNoParent targetNoParent)
    (iso.section14CanonicalPresentations_map root isRoot connected) epsilon fixed

/-- Every complete real test transports with the original regular source.
No integrability premise is needed for this equality of Bochner integrals;
this statement does not assert physical convergence. -/
theorem section14Canonical_retained_integral
    (iso : LabeledMoleculeIso source target)
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (current : source.data.incidence.Atom)
    (sourceNoParent : ∀ parent : source.data.incidence.Atom,
      ¬ source.data.incidence.Parent parent current)
    (targetNoParent : ∀ parent : target.data.incidence.Atom,
      ¬ target.data.incidence.Parent parent (iso.dataIso.incidenceIso.atomEquiv current))
    (epsilon : ℝ) (fixed : FixedTopPhase d source.data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.data.incidence → ℝ) :
    (∫ state, Q (iso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d state)
      ∂retainedFixedTopKernel (source.section14CanonicalLastSchedule current sourceNoParent)
        source.wellFormed.linePathWellFormed source.section14CanonicalPresentations epsilon fixed) =
      ∫ state, Q state
      ∂retainedFixedTopKernel
        (target.section14CanonicalLastSchedule (iso.dataIso.incidenceIso.atomEquiv current) targetNoParent)
        target.wellFormed.linePathWellFormed target.section14CanonicalPresentations epsilon
        (fixedPhaseEquiv iso.dataIso.incidenceIso d fixed) := by
  rw [← integral_map_equiv, iso.section14Canonical_retained_map root isRoot connected
    current sourceNoParent targetNoParent epsilon fixed]

end

end Boltzmann.Molecule.LabeledMoleculeIso
