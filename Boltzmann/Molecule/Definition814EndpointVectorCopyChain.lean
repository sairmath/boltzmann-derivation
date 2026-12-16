module

public import Boltzmann.Molecule.Definition814SingletonFirstAnchor
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Boltzmann.Molecule.Definition73LocalVectorDelta

/-!
# A genuine endpoint vector kernel coupled to its original bond copy chain

The local endpoint has two ordered outgoing phases, not one independent
anchor variable. Its original C/O vector kernel first produces BOTH
phases. The chosen actual branch then roots the independently constructed
residual-Dirac copy chain on the SAME original segment bonds.

The singleton-lowest consumer locates the already constructed actual top
anchor port in a genuine Definition 7.3 branch presentation. Its exact raw
edge is used by the existing all-edge update, and the joint test retains
that updated source reader and every original bond coordinate. No branch,
position time shear, factor, or original coordinate is silently dropped.
The updated all-edge reader and the original bond block are both retained
as arguments of the joint test; gluing all remaining shared coordinates
into a complete global state is not asserted here.

For a C endpoint, the root is the corresponding component of the full
elastic serial OUTPUT, not the raw bottom-edge phase. For O, the serial
output is the unchanged input pair. The identities hold for arbitrary
real time and epsilon, every dimension, and one-bond chains (zero copy
constraints). They concern the actual vector kernel; the scalar radial
factor, global singular product, fixed-fiber compatibility of the local
update, and the paper's literal external-bottom convention remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.EndpointVectorCopyChain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}

/-- Transport the independently recursive copy-chain fiber to exactly the
original bond subtype, in its existing high-to-low order. The root is a
parameter, not an additional phase integrated against volume here. -/
def endpointOriginalBondCopyFiber (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (root : PhasePoint d) : Measure (OriginalBond segment → PhasePoint d) :=
  (definition814CopyChainFiber d n root).map
    (definition814ChainCoordinateReader (chainBondIndexEquiv segment n lengthEq))

/-- Exact native unit normalization follows from the existing recursive
residual-chain proof and the exact original-coordinate reader. -/
theorem endpointOriginalBondCopyFiber_eq_dirac (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (root : PhasePoint d) :
    endpointOriginalBondCopyFiber segment d n lengthEq root =
      Measure.dirac (fun _ : OriginalBond segment => root) := by
  rw [endpointOriginalBondCopyFiber, definition814CopyChainFiber_eq_dirac]
  exact Measure.map_dirac' (measurable_definition814ChainCoordinateReader
    (chainBondIndexEquiv segment n lengthEq)) _

/-- The same original bond fiber depends measurably on its retained root. -/
theorem measurable_endpointOriginalBondCopyFiber (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1) :
    Measurable (endpointOriginalBondCopyFiber segment d n lengthEq) := by
  have identity : endpointOriginalBondCopyFiber segment d n lengthEq =
      (fun root : PhasePoint d => Measure.dirac (fun _ : OriginalBond segment => root)) :=
    funext (endpointOriginalBondCopyFiber_eq_dirac segment d n lengthEq)
  rw [identity]
  exact Measure.measurable_dirac.comp
    (measurable_pi_iff.mpr fun _ => measurable_id)

/-- Evaluate every original bond coordinate, with an arbitrary joint test
allowed later; no finite-integral or contact hypothesis is needed. -/
theorem lintegral_endpointOriginalBondCopyFiber (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (root : PhasePoint d) (Q : (OriginalBond segment → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ phases, Q phases ∂endpointOriginalBondCopyFiber segment d n lengthEq root) =
      Q (fun _ => root) := by
  rw [endpointOriginalBondCopyFiber_eq_dirac]
  exact lintegral_dirac _ Q

/-- Couple the original FULL ordered endpoint vector kernel to the chain
rooted at its chosen serial output branch. The SAME Q sees both outgoing
phases and all original bonds, with exact normalization and no new factor. -/
theorem lintegral_endpointVector_originalBondCopy (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (kind : AtomKind) (epsilon : ℝ)
    (input : ℝ × (PhasePoint d × PhasePoint d)) (slot : Fin 2)
    (Q : (PhasePoint d × PhasePoint d) → (OriginalBond segment → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ outgoing, ∫⁻ phases, Q outgoing phases
      ∂endpointOriginalBondCopyFiber segment d n lengthEq
        (definition73PhasePairAtSlot outgoing slot)
      ∂definition73VectorDiracKernel kind epsilon input) =
      Q (definition73SerialOutput kind epsilon input)
        (fun _ => definition73PhasePairAtSlot
          (definition73SerialOutput kind epsilon input) slot) := by
  simp_rw [lintegral_endpointOriginalBondCopyFiber]
  exact lintegral_definition73VectorDiracKernel kind epsilon input _

/-- The printed incoming flux can be retained literally once. This still
does not assert inclusion of the scalar radial contact distribution. -/
theorem lintegral_endpointFluxVector_originalBondCopy (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (kind : AtomKind) (epsilon : ℝ)
    (input : ℝ × (PhasePoint d × PhasePoint d)) (slot : Fin 2)
    (Q : (PhasePoint d × PhasePoint d) → (OriginalBond segment → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ outgoing, ∫⁻ phases, Q outgoing phases
      ∂endpointOriginalBondCopyFiber segment d n lengthEq
        (definition73PhasePairAtSlot outgoing slot)
      ∂definition73FluxVectorKernel kind epsilon input) =
      definition73IncomingFlux epsilon input *
        Q (definition73SerialOutput kind epsilon input)
          (fun _ => definition73PhasePairAtSlot
            (definition73SerialOutput kind epsilon input) slot) := by
  simp_rw [lintegral_endpointOriginalBondCopyFiber]
  exact lintegral_definition73FluxVectorKernel kind epsilon input _

variable (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
  (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
  (order : segment.atomsLowToHigh = first :: rest)
  (presentation : M.Definition73AtomBranchPresentation first)

/-- Locate the actual singleton-first incoming-bond TOP port in the
original two-slot presentation. It is not assigned a fictitious bottom slot. -/
def singletonEndpointAnchorSlot : Fin 2 :=
  if singletonFirstAnchorPort hpath segment nonempty first rest order =
      presentation.topFirst then 0 else 1

/-- The chosen slot is literally the original anchor port. -/
theorem singletonEndpointAnchorSlot_port :
    presentation.topPortAtSlot
      (singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation) =
        singletonFirstAnchorPort hpath segment nonempty first rest order := by
  have member : singletonFirstAnchorPort hpath segment nonempty first rest order ∈
      M.topPortsAt first :=
    (M.mem_topPortsAt first _).mpr
      ⟨singletonFirstAnchorPort_atom hpath segment nonempty first rest order,
        singletonFirstAnchorPort_side hpath segment nonempty first rest order⟩
  unfold singletonEndpointAnchorSlot
  split_ifs with atFirst
  · simpa only [RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_zero]
      using atFirst.symm
  · have atSecond := (presentation.top_exhaustive _ member).resolve_left atFirst
    simpa only [RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_one]
      using atSecond.symm

/-- The slot retains precisely the actual original incoming bond, including
its raw identity, not just its membership in the segment or its line. -/
theorem singletonEndpointAnchorSlot_edge :
    presentation.topEdgeAtSlot
      (singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation) =
        (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val := by
  unfold RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot
  rw [singletonEndpointAnchorSlot_port, singletonFirstAnchorPort_edge]

/-- The literal all-edge update writes this chosen output component at the
same original bond. No preservation of other fixed-end fibers is claimed. -/
theorem singletonEndpointAnchorSlot_update_phase {d : ℕ}
    (source : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    presentation.updateOutgoingAllEdgePhase source outgoing
      (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val =
        definition73PhasePairAtSlot outgoing
          (singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation) := by
  rw [← singletonEndpointAnchorSlot_edge hpath segment nonempty first rest order presentation]
  exact presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath source outgoing _

/-- A concrete source-facing consumer: the arbitrary SAME joint test
retains the existing all-edge updated reader and the exact original bond
chain. Both original endpoint output branches are integrated and retained.
The root on the right is the actual serial output at the proved TOP slot;
for C it includes scattering and the position time shear. -/
theorem lintegral_singletonEndpointVector_originalBondCopy
    (d n : ℕ) (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (epsilon time : ℝ) (source : Definition73AllEdgePhaseConfiguration d M)
    (Q : Definition73AllEdgePhaseConfiguration d M →
      (OriginalBond segment → PhasePoint d) → ℝ≥0∞) :
    let slot := singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation
    let output := definition73SerialOutput (M.atomKind first) epsilon
      (time, presentation.incomingPhasePair source)
    (∫⁻ outgoing, ∫⁻ phases, Q (presentation.updateOutgoingAllEdgePhase source outgoing) phases
      ∂endpointOriginalBondCopyFiber segment d n lengthEq
        (presentation.updateOutgoingAllEdgePhase source outgoing
          (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val)
      ∂definition73VectorDiracKernel (M.atomKind first) epsilon
        (time, presentation.incomingPhasePair source)) =
      Q (presentation.updateOutgoingAllEdgePhase source output)
        (fun _ => definition73PhasePairAtSlot output slot) := by
  dsimp only
  simp_rw [singletonEndpointAnchorSlot_update_phase]
  exact lintegral_endpointVector_originalBondCopy segment d n lengthEq
    (M.atomKind first) epsilon (time, presentation.incomingPhasePair source)
    (singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation)
    (fun outgoing phases => Q (presentation.updateOutgoingAllEdgePhase source outgoing) phases)

end
end Boltzmann.Molecule.RawIncidence.OvSegment.EndpointVectorCopyChain
