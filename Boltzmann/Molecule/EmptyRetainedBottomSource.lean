module

public import Boltzmann.Molecule.ActualEmptyCutCollapse
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition73RawScheduleIndependence

/-!
# The genuine bottom source on an actually empty index block

The empty leaf and empty child in the bottom fixed-tree application need
unit Dirac only AFTER all actual edges and atoms have been proved absent.
The original no-empty-edge geometry and true port arities give this absence.
We then use the independently constructed bottom raw kernel's regular-state
Dirac theorem and the literal empty complement volume, not the top source
or support alone. Original isolated empty-edge components are not collapsed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.EmptyRetainedBottomSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- A genuinely empty bottom block has unit source mass. Zero atoms without
the original no-empty-edge property would not justify this conclusion. -/
theorem retainedFixedBottomKernel_eq_dirac_of_zero_atoms_noEmpty
    (data : MoleculeData) (wf : data.WellFormed)
    (zero : data.incidence.atomCount = 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (d : ℕ) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    retainedFixedBottomKernel schedule presentations epsilon fixed =
      Measure.dirac state := by
  letI : IsEmpty data.incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    have bounded := atom.val.isLt
    omega
  letI := ActualEmptyCutCollapse.isEmpty_edges_of_zero_atoms_noEmpty
    data wf zero noEmpty
  letI : IsEmpty (ComplementBottomEdge data.incidence) :=
    ⟨fun edge => isEmptyElim edge.1.1⟩
  have raw (other : ComplementBottomPhase d data.incidence) :
      schedule.definition73RawBottomBoundaryKernel presentations epsilon
        ((bottomSplit d data.incidence).symm (fixed, other)) =
          Measure.dirac state := by
    apply schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      wf.linePathWellFormed presentations epsilon _ state
    · exact funext fun edge => isEmptyElim edge.1
    · exact fun atom => isEmptyElim atom
  apply Measure.ext
  intro states measurableStates
  rw [retainedFixedBottomKernel_apply schedule presentations epsilon fixed measurableStates]
  simp_rw [raw]
  rw [Measure.volume_pi_eq_dirac]
  simp

end

end Boltzmann.Molecule.EmptyRetainedBottomSource
