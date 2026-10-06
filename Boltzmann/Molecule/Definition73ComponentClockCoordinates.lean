module

public import Boltzmann.Molecule.Definition73RegularClockCoordinates
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Independent clocks on actual complete molecule components

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.2 and Definition 7.3,
equations (7.3)--(7.5), printed pages 25--26 and 64--67. The components here
are the existing complete edge-incidence components, not C-clusters or
components of the initial-link graph. Every incident edge has its atom's
actual component owner, so a separate origin per component is a uniform
clock change at each local C/O contact.

These are exact measurable equivalences on the original all-edge/time and
all-bottom phase carriers. Empty ends remain present. The bottom map
preserves ordinary phase volume, and the local regular-contact predicate
is covariant in both directions for all real diameters and dimensions.
No time-domain invariance, initial-link weight invariance, exceptional-set
nullity or physical-indicator statement is asserted. In particular, this
coordinate construction does not separate event times within one complete
component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Apply the clock origin of each bottom edge's actual complete component. -/
def definition73BottomComponentClockMeasurableEquiv
    (origins : M.MoleculeComponent → ℝ) :
    Definition73BottomEndPhaseConfiguration d M ≃ᵐ
      Definition73BottomEndPhaseConfiguration d M where
  toEquiv :=
    { toFun := fun bottom edge ↦
        Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge.1)) (bottom edge)
      invFun := fun bottom edge ↦
        Kinetic.freeTransport (origins (M.moleculeComponentOfEdge edge.1)) (bottom edge)
      left_inv := by
        intro bottom
        funext edge
        change Kinetic.freeTransport (origins (M.moleculeComponentOfEdge edge.1))
          (Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge.1))
            (bottom edge)) = _
        rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
      right_inv := by
        intro bottom
        funext edge
        change Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge.1))
          (Kinetic.freeTransport (origins (M.moleculeComponentOfEdge edge.1))
            (bottom edge)) = _
        rw [← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero] }
  measurable_toFun := measurable_pi_lambda _ fun edge ↦
    (Kinetic.measurable_freeTransport (-origins (M.moleculeComponentOfEdge edge.1))).comp
      (measurable_pi_apply edge)
  measurable_invFun := measurable_pi_lambda _ fun edge ↦
    (Kinetic.measurable_freeTransport (origins (M.moleculeComponentOfEdge edge.1))).comp
      (measurable_pi_apply edge)

/-- All real atom times and edge phases use their actual component origins. -/
def definition73AllEdgeComponentClockMeasurableEquiv
    (hbottom : M.AtomsHaveTwoBottomPorts) (origins : M.MoleculeComponent → ℝ) :
    Definition73AllEdgeRealAssociatedVariables d M ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d M where
  toEquiv :=
    { toFun := fun state ↦
        (fun edge ↦ Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge))
          (state.1 edge),
          fun atom ↦ state.2 atom + origins (M.moleculeComponentOfAtom hbottom atom))
      invFun := fun state ↦
        (fun edge ↦ Kinetic.freeTransport (origins (M.moleculeComponentOfEdge edge))
          (state.1 edge),
          fun atom ↦ state.2 atom - origins (M.moleculeComponentOfAtom hbottom atom))
      left_inv := by
        intro state
        apply Prod.ext
        · funext edge
          change Kinetic.freeTransport (origins (M.moleculeComponentOfEdge edge))
            (Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge))
              (state.1 edge)) = _
          rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
        · funext atom
          exact add_sub_cancel_right (state.2 atom)
            (origins (M.moleculeComponentOfAtom hbottom atom))
      right_inv := by
        intro state
        apply Prod.ext
        · funext edge
          change Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge))
            (Kinetic.freeTransport (origins (M.moleculeComponentOfEdge edge))
              (state.1 edge)) = _
          rw [← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
        · funext atom
          exact sub_add_cancel (state.2 atom)
            (origins (M.moleculeComponentOfAtom hbottom atom)) }
  measurable_toFun := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
      (fun edge ↦ Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge))
        (state.1 edge),
        fun atom ↦ state.2 atom + origins (M.moleculeComponentOfAtom hbottom atom)))
    unfold Kinetic.freeTransport
    fun_prop
  measurable_invFun := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
      (fun edge ↦ Kinetic.freeTransport (origins (M.moleculeComponentOfEdge edge))
        (state.1 edge),
        fun atom ↦ state.2 atom - origins (M.moleculeComponentOfAtom hbottom atom)))
    unfold Kinetic.freeTransport
    fun_prop

/-- Literal component-specific readers; no atom time or edge is discarded. -/
theorem definition73AllEdgeComponentClockMeasurableEquiv_apply
    (hbottom : M.AtomsHaveTwoBottomPorts) (origins : M.MoleculeComponent → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AllEdgeComponentClockMeasurableEquiv hbottom origins state =
      (fun edge ↦ Kinetic.freeTransport (-origins (M.moleculeComponentOfEdge edge))
        (state.1 edge),
        fun atom ↦ state.2 atom + origins (M.moleculeComponentOfAtom hbottom atom)) := rfl

-- Use the actual bottom enumeration of the regular joint measure.
attribute [local instance 2000] Fintype.ofFinite

/-- Every componentwise bottom shear preserves the actual ordinary volume. -/
theorem measurePreserving_definition73BottomComponentClockMeasurableEquiv
    (origins : M.MoleculeComponent → ℝ) :
    MeasurePreserving
      (definition73BottomComponentClockMeasurableEquiv (d := d) origins)
      volume volume := by
  exact MeasureTheory.volume_preserving_pi fun edge : M.BottomEnd ↦
    Kinetic.measurePreserving_freeTransport (-origins (M.moleculeComponentOfEdge edge.1))

/-- Origins vary measurably on the complete component-indexed parameter carrier. -/
theorem measurable_definition73BottomComponentClock_joint :
    Measurable (fun input :
        (M.MoleculeComponent → ℝ) × Definition73BottomEndPhaseConfiguration d M ↦
      definition73BottomComponentClockMeasurableEquiv input.1 input.2) := by
  change Measurable (fun input :
      (M.MoleculeComponent → ℝ) × Definition73BottomEndPhaseConfiguration d M ↦
    fun edge ↦ Kinetic.freeTransport
      (-input.1 (M.moleculeComponentOfEdge edge.1)) (input.2 edge))
  unfold Kinetic.freeTransport
  fun_prop

/-- The actual bottom restriction commutes with the component clock change. -/
theorem definition73BottomEndPhaseRestriction_componentClock
    (hbottom : M.AtomsHaveTwoBottomPorts) (origins : M.MoleculeComponent → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73BottomEndPhaseRestriction
        (definition73AllEdgeComponentClockMeasurableEquiv hbottom origins state).1 =
      definition73BottomComponentClockMeasurableEquiv origins
        (definition73BottomEndPhaseRestriction state.1) := rfl

private theorem componentOrigin_portEdge
    (hbottom : M.AtomsHaveTwoBottomPorts) (origins : M.MoleculeComponent → ℝ)
    (atom : M.Atom) (side : Side) (port : M.Port)
    (hport : port ∈ M.portsAtAtomOnSide atom side) :
    origins (M.moleculeComponentOfEdge (M.portEdge port)) =
      origins (M.moleculeComponentOfAtom hbottom atom) := by
  exact congrArg origins
    (M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence hbottom atom side
      (M.portEdge port) ⟨port, hport, rfl⟩)

namespace RawIncidence.Definition73AtomBranchPresentation

/-- Each atom sees one uniform clock on all four actual incident edges.
Consequently its original C/O regular-contact conjunction is invariant. -/
theorem definition73RegularContactStateSet_componentClock_iff
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (hbottom : M.AtomsHaveTwoBottomPorts) (epsilon : ℝ)
    (origins : M.MoleculeComponent → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AllEdgeComponentClockMeasurableEquiv hbottom origins state ∈
        presentation.definition73RegularContactStateSet epsilon ↔
      state ∈ presentation.definition73RegularContactStateSet epsilon := by
  let origin := origins (M.moleculeComponentOfAtom hbottom atom)
  let changed := definition73AllEdgeComponentClockMeasurableEquiv hbottom origins state
  let uniform := definition73AllEdgeClockOriginMeasurableEquiv origin state
  have hincoming : presentation.incomingPhasePair changed.1 =
      presentation.incomingPhasePair uniform.1 := by
    change
      (Kinetic.freeTransport
          (-origins (M.moleculeComponentOfEdge (M.portEdge presentation.bottomFirst)))
          (state.1 (M.portEdge presentation.bottomFirst)),
        Kinetic.freeTransport
          (-origins (M.moleculeComponentOfEdge (M.portEdge presentation.bottomSecond)))
          (state.1 (M.portEdge presentation.bottomSecond))) = _
    rw [componentOrigin_portEdge hbottom origins atom .bottom presentation.bottomFirst
        presentation.bottomFirst_mem,
      componentOrigin_portEdge hbottom origins atom .bottom presentation.bottomSecond
        presentation.bottomSecond_mem]
    rfl
  have houtgoing : presentation.outgoingPhasePair changed.1 =
      presentation.outgoingPhasePair uniform.1 := by
    change
      (Kinetic.freeTransport
          (-origins (M.moleculeComponentOfEdge (M.portEdge presentation.topFirst)))
          (state.1 (M.portEdge presentation.topFirst)),
        Kinetic.freeTransport
          (-origins (M.moleculeComponentOfEdge (M.portEdge presentation.topSecond)))
          (state.1 (M.portEdge presentation.topSecond))) = _
    rw [componentOrigin_portEdge hbottom origins atom .top presentation.topFirst
        presentation.topFirst_mem,
      componentOrigin_portEdge hbottom origins atom .top presentation.topSecond
        presentation.topSecond_mem]
    rfl
  have hcompare : changed ∈ presentation.definition73RegularContactStateSet epsilon ↔
      uniform ∈ presentation.definition73RegularContactStateSet epsilon := by
    simp only [definition73RegularContactStateSet, Set.mem_setOf_eq, hincoming, houtgoing]
    rfl
  exact hcompare.trans
    (presentation.definition73RegularContactStateSet_clockOrigin_iff epsilon origin state)

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
