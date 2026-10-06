module

public import Boltzmann.Molecule.Section14RootSegmentLines
public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor

/-!
# Literal phases and ordered atom data of the root-segment split

The same original schedule is lawful because every output parent step is
original. The four ports and their branch order are unchanged. Copying
each split edge from its literal original edge therefore preserves every
local phase pair, signed time, printed residual and incoming flux, before
any measure is imposed. These are the actual data for Point 4's operator
comparison; pointwise factor equality alone is not measure equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

def schedule (original : M.Definition73AtomLinearization) :
    (incidence root).Definition73AtomLinearization where
  atomAt := original.atomAt
  index_lt_of_precedes := by
    intro child parent precedes
    exact original.indexOf_lt_of_precedes
      (Relation.TransGen.mono (raw_parent_original root) _ _ precedes)

private theorem serialPair_iff (atom : M.Atom) (bottom top : M.Port) :
    (incidence root).Definition73SerialPairAt atom bottom top ↔
      M.Definition73SerialPairAt atom bottom top := by
  have rawSerial (hb : bottom ∈ M.bottomPortsAt atom) (ht : top ∈ M.topPortsAt atom)
      (owner : (raw root).lineOfEdge ((raw root).portEdge bottom) =
        (raw root).lineOfEdge ((raw root).portEdge top)) :
      (raw root).SerialAt atom ((raw root).portEdge bottom) ((raw root).portEdge top) :=
    ⟨((raw root).edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨bottom, ((M.mem_bottomPortsAt _ _).mp hb).1, ((M.mem_bottomPortsAt _ _).mp hb).2, rfl⟩,
      ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨top, ((M.mem_topPortsAt _ _).mp ht).1, ((M.mem_topPortsAt _ _).mp ht).2, rfl⟩, owner⟩
  constructor
  · intro paired
    have localPair : (incidence root).SerialAt atom
        ((raw root).portEdge bottom) ((raw root).portEdge top) :=
      ⟨((incidence root).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨bottom, ((M.mem_bottomPortsAt _ _).mp paired.1).1,
            ((M.mem_bottomPortsAt _ _).mp paired.1).2, rfl⟩,
        ((incidence root).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨top, ((M.mem_topPortsAt _ _).mp paired.2.1).1,
            ((M.mem_topPortsAt _ _).mp paired.2.1).2, rfl⟩, paired.2.2⟩
    have originalPair := ((raw root).toyCutReline_serialAt _ _ _).mp localPair
    refine ⟨paired.1, paired.2.1, ?_⟩
    exact (raw_lineOfPort root bottom).symm.trans
      (originalPair.2.2.trans (raw_lineOfPort root top))
  · intro paired
    have owner := (raw_lineOfPort root bottom).trans (paired.2.2.trans (raw_lineOfPort root top).symm)
    have localPair := ((raw root).toyCutReline_serialAt _ _ _).mpr
      (rawSerial paired.1 paired.2.1 owner)
    exact ⟨paired.1, paired.2.1, localPair.2.2⟩

/-- Retain exactly the original four ports and their original branch order. -/
def presentation {atom : M.Atom} (original : M.Definition73AtomBranchPresentation atom) :
    (incidence root).Definition73AtomBranchPresentation atom where
  bottomFirst := original.bottomFirst
  bottomSecond := original.bottomSecond
  topFirst := original.topFirst
  topSecond := original.topSecond
  bottomFirst_mem := original.bottomFirst_mem
  bottomSecond_mem := original.bottomSecond_mem
  topFirst_mem := original.topFirst_mem
  topSecond_mem := original.topSecond_mem
  bottomFirst_ne_second := original.bottomFirst_ne_second
  topFirst_ne_second := original.topFirst_ne_second
  first_serial := (serialPair_iff root atom _ _).mpr original.first_serial
  second_serial := (serialPair_iff root atom _ _).mpr original.second_serial
  bottom_exhaustive := original.bottom_exhaustive
  top_exhaustive := original.top_exhaustive

def presentations (original : M.Definition73AtomBranchPresentationFamily) :
    (incidence root).Definition73AtomBranchPresentationFamily := fun atom => presentation root (original atom)

/-- Both copies of a split bond read that same original edge phase. -/
def phaseCopy {d : ℕ} (original : Definition73AllEdgePhaseConfiguration d M) :
    Definition73AllEdgePhaseConfiguration d (incidence root) :=
  fun edge => original (originalEdge root ((edgeNaming root).symm edge))

theorem phaseCopy_port {d : ℕ} (original : Definition73AllEdgePhaseConfiguration d M)
    (port : M.Port) : phaseCopy root original ((incidence root).portEdge port) =
      original (M.portEdge port) := by
  change original (originalEdge root ((edgeNaming root).symm
    (edgeNaming root (portTarget root port)))) = _
  rw [Equiv.symm_apply_apply, originalEdge_portTarget]

def stateCopy {d : ℕ} (original : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d (incidence root) :=
  (phaseCopy root original.1, original.2)

theorem measurable_stateCopy (d : ℕ) : Measurable (stateCopy root (d := d)) :=
  (measurable_pi_lambda _ fun edge =>
    (measurable_pi_apply (originalEdge root ((edgeNaming root).symm edge))).comp measurable_fst).prodMk
      measurable_snd

theorem presentation_phasePairs {d : ℕ} {atom : M.Atom}
    (original : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    (presentation root original).incomingPhasePair (phaseCopy root phases) =
        original.incomingPhasePair phases ∧
      (presentation root original).outgoingPhasePair (phaseCopy root phases) =
        original.outgoingPhasePair phases :=
  ⟨Prod.ext (phaseCopy_port root phases original.bottomFirst)
      (phaseCopy_port root phases original.bottomSecond),
    Prod.ext (phaseCopy_port root phases original.topFirst)
      (phaseCopy_port root phases original.topSecond)⟩

theorem literalPrintedResidual {d : ℕ} (original : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) :
    definition73AllEdgeLiteralPrintedResidual (presentations root original) epsilon
        (stateCopy root state) atom = definition73AllEdgeLiteralPrintedResidual original epsilon state atom := by
  have pairs := presentation_phasePairs root (original atom) state.1
  simp only [definition73AllEdgeLiteralPrintedResidual, presentations, stateCopy]
  rw [pairs.1, pairs.2]
  rfl

theorem incomingFlux {d : ℕ} (original : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) :
    definition73IncomingFlux epsilon ((stateCopy root state).2 atom,
        (presentations root original atom).incomingPhasePair (stateCopy root state).1) =
      definition73IncomingFlux epsilon (state.2 atom, (original atom).incomingPhasePair state.1) := by
  change definition73IncomingFlux epsilon (state.2 atom,
    (presentation root (original atom)).incomingPhasePair (phaseCopy root state.1)) = _
  rw [(presentation_phasePairs root (original atom) state.1).1]

end
end Boltzmann.Molecule.Section14RootSegment
