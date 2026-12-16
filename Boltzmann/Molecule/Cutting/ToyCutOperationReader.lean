module

public import Boltzmann.Molecule.Cutting.ToyCutOperationPorts
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment

/-!
# The same original reader in actual consecutive cut outputs

Every output edge reads its original edge phase, and every output atom reads
its original real time. In particular the free and fixed copies of a cut bond
read the same original phase. The second map is defined by composition
through the actual first fixed remainder, matching residual-only cutting.

Supports are exact images of the same supplied original support. The image
composition theorem retains that common source; it does not replace joint
information by a product of independently chosen images. No measure identity,
source-factor recomputation, new goodness hypothesis or integral factorization
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Copy the original all-edge real reader to an actual first standalone
output, including inherited and newly cut free/fixed edge copies. -/
def toyCutOutputReader (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (data.toyCutOutput hdata A side).incidence :=
  (fun edge => z.1 (data.toyCutOutputEdgeOriginal hdata A side edge),
    fun atom => z.2 (data.toyCutOutputAtoms hdata A side atom).val)

/-- The phase and time read at an actual first-output port are those of
the same original port's edge and atom. -/
theorem toyCutOutputReader_port (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (port : (data.toyCutOutput hdata A side).incidence.Port) :
    (data.toyCutOutputReader hdata A side d z).1
      ((data.toyCutOutput hdata A side).incidence.portEdge port) =
        z.1 (data.incidence.portEdge (data.toyCutOutputPorts hdata A side port).val) ∧
    (data.toyCutOutputReader hdata A side d z).2
      ((data.toyCutOutput hdata A side).incidence.portAtom port) =
        z.2 (data.incidence.portAtom (data.toyCutOutputPorts hdata A side port).val) := by
  have read := data.toyCutOutput_port_incidence hdata A side port
  constructor
  · exact congrArg z.1 read.2.2
  · exact congrArg z.2 read.1

/-- Copy to the second output by first copying to the actual fixed remainder,
and only then applying the second cut reader. -/
def toyCutSecondOutputReader (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d
      (data.toyCutSecondOutput hdata A B side).incidence :=
  (data.toyCutOutput hdata A false).toyCutOutputReader
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side d
    (data.toyCutOutputReader hdata A false d z)

/-- The composed reader is exactly original-edge and original-atom copying
through the two actual carrier decoders. -/
theorem toyCutSecondOutputReader_original (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.toyCutSecondOutputReader hdata A B side d z =
      (fun edge => z.1 (data.toyCutSecondOutputEdgeOriginal hdata A B side edge),
        fun atom => z.2 (data.toyCutSecondOutputAtoms hdata A B side atom).val) := rfl

set_option maxHeartbeats 800000 in
/-- Each actual second-output port retains the same original phase/time
readings through the first fixed remainder. -/
theorem toyCutSecondOutputReader_port (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (port : (data.toyCutSecondOutput hdata A B side).incidence.Port) :
    (data.toyCutSecondOutputReader hdata A B side d z).1
      ((data.toyCutSecondOutput hdata A B side).incidence.portEdge port) =
        z.1 (data.incidence.portEdge (data.toyCutSecondOutputPorts hdata A B side port).val) ∧
    (data.toyCutSecondOutputReader hdata A B side d z).2
      ((data.toyCutSecondOutput hdata A B side).incidence.portAtom port) =
        z.2 (data.incidence.portAtom (data.toyCutSecondOutputPorts hdata A B side port).val) := by
  have read := data.toyCutSecondOutput_port_incidence hdata A B side port
  rw [data.toyCutSecondOutputReader_original]
  constructor
  · exact congrArg z.1 read.2.2
  · exact congrArg z.2 read.1

/-- The second support is the image of the same original support. Sequential
image through the first fixed remainder is exactly that direct image. -/
theorem toyCutSecondOutputReader_image (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    data.toyCutSecondOutputReader hdata A B side d '' support =
      (data.toyCutOutput hdata A false).toyCutOutputReader
        (data.toyCutOutput_wellFormed hdata A false)
        (data.toyCutRemainingSelection hdata A B) side d ''
          (data.toyCutOutputReader hdata A false d '' support) := by
  rw [Set.image_image]
  rfl

end
end Boltzmann.Molecule.MoleculeData
