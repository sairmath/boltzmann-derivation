module

public import Boltzmann.Estimates.ActualLayerCutEnergyFrontier
public import Boltzmann.Molecule.LayerCutRawRelations
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Ordered original velocities on the actual temporal layer cut

Locked arXiv:2408.07818v3, printed93--94, Proposition9.8 Part4.
The four original ordered ports at each retained atom are transported by
the existing actual layer-port naming. Membership, distinctness, exhaustive
side fibers and literal serial line ownership prove the target branch
presentation. No new branch ordering or supplied alignment is used.

The velocity map is the SAME cutVelocity already used in the actual layer
energy frontier. Its values on the synthetic empty branch remain arbitrary.
Every presented port lands in the retained-original-edge branch, so all four
slot velocities, local squared energy and O-serial copying are unchanged.
The actual atom equivalence then identifies the full cut incoming product
with the original product over atomsAt layer, and proves its exact count.

This is a Section9 consumer of the existing temporal-cut construction.
No momentum, source measure, layer qualification, global clock estimate or
multilayer Gaussian conclusion is assumed or claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerVelocityTransport

open Classical MoleculeData
open ActualLayerCutEnergyFrontier (cutVelocity)
open RawIncidence.Definition73AtomBranchPresentation
open scoped BigOperators

noncomputable section

/-- Keep the ORIGINAL ordered serial branches at each actual layer atom,
using only the literal retained-port and occurring-line naming maps. -/
def presentationFamily (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    (data.layerCutMoleculeData wellFormed layer).incidence.Definition73AtomBranchPresentationFamily := by
  intro atom
  let output := (data.layerCutMoleculeData wellFormed layer).incidence
  let originalAtom := (data.layerCutAtomEquivIdentity layer).symm atom
  let original := presentations originalAtom.1
  let retained (port : data.incidence.Port)
      (atAtom : data.incidence.portAtom port = originalAtom.1) : data.LayerPort layer :=
    ⟨port, by rw [atAtom]; exact (data.layers.mem_atomsAt layer _).mp originalAtom.2⟩
  let firstBottom := retained original.bottomFirst
    ((data.incidence.mem_bottomPortsAt originalAtom.1 _).mp original.bottomFirst_mem).1
  let secondBottom := retained original.bottomSecond
    ((data.incidence.mem_bottomPortsAt originalAtom.1 _).mp original.bottomSecond_mem).1
  let firstTop := retained original.topFirst
    ((data.incidence.mem_topPortsAt originalAtom.1 _).mp original.topFirst_mem).1
  let secondTop := retained original.topSecond
    ((data.incidence.mem_topPortsAt originalAtom.1 _).mp original.topSecond_mem).1
  have membership (side : Side) (port : data.LayerPort layer)
      (member : port.1 ∈ data.incidence.portsAtAtomOnSide originalAtom.1 side) :
      data.layerCutPortEquivIdentity layer port ∈ output.portsAtAtomOnSide atom side := by
    have source := (data.incidence.mem_portsAtAtomOnSide originalAtom.1 side port.1).mp member
    apply (output.mem_portsAtAtomOnSide atom side _).mpr
    erw [layerCutRawIncidence_portAtom_naming, layerCutRawIncidence_portSide_naming]
    refine ⟨?_, source.2⟩
    have atAtom : data.layerPortAtom layer port = originalAtom := Subtype.ext source.1
    exact (congrArg (data.layerCutAtomEquivIdentity layer) atAtom).trans
      ((data.layerCutAtomEquivIdentity layer).apply_symm_apply atom)
  have ownerEquality (first second : data.LayerPort layer)
      (equal : data.incidence.lineOfEdge (data.incidence.portEdge first.1) =
        data.incidence.lineOfEdge (data.incidence.portEdge second.1)) :
      output.lineOfEdge (output.portEdge (data.layerCutPortEquivIdentity layer first)) =
        output.lineOfEdge (output.portEdge (data.layerCutPortEquivIdentity layer second)) := by
    erw [layerCutRawIncidence_portEdge_naming, layerCutRawIncidence_portEdge_naming,
      layerCutRawIncidence_lineOfEdge_naming, layerCutRawIncidence_lineOfEdge_naming,
      layerCutEdgeLine_port, layerCutEdgeLine_port]
    exact congrArg (data.layerCutLineEquivIdentity layer) (Subtype.ext equal)
  have exhaustive (side : Side) (first second : data.LayerPort layer)
      (sourceExhaustive : ∀ port : data.incidence.Port,
        port ∈ data.incidence.portsAtAtomOnSide originalAtom.1 side →
          port = first.1 ∨ port = second.1) :
      ∀ port : output.Port, port ∈ output.portsAtAtomOnSide atom side →
        port = data.layerCutPortEquivIdentity layer first ∨
          port = data.layerCutPortEquivIdentity layer second := by
    intro targetPort member
    obtain ⟨port, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective targetPort
    have source := (output.mem_portsAtAtomOnSide atom side _).mp member
    erw [layerCutRawIncidence_portAtom_naming, layerCutRawIncidence_portSide_naming] at source
    have atAtom : data.layerPortAtom layer port = originalAtom :=
      (data.layerCutAtomEquivIdentity layer).injective
        (source.1.trans ((data.layerCutAtomEquivIdentity layer).apply_symm_apply atom).symm)
    have sourceMember : port.1 ∈ data.incidence.portsAtAtomOnSide originalAtom.1 side :=
      (data.incidence.mem_portsAtAtomOnSide originalAtom.1 side port.1).mpr
        ⟨congrArg Subtype.val atAtom, source.2⟩
    rcases sourceExhaustive port.1 sourceMember with firstEq | secondEq
    · exact Or.inl (congrArg (data.layerCutPortEquivIdentity layer) (Subtype.ext firstEq))
    · exact Or.inr (congrArg (data.layerCutPortEquivIdentity layer) (Subtype.ext secondEq))
  have firstBottomMem := membership .bottom firstBottom original.bottomFirst_mem
  have secondBottomMem := membership .bottom secondBottom original.bottomSecond_mem
  have firstTopMem := membership .top firstTop original.topFirst_mem
  have secondTopMem := membership .top secondTop original.topSecond_mem
  refine
    { bottomFirst := data.layerCutPortEquivIdentity layer firstBottom
      bottomSecond := data.layerCutPortEquivIdentity layer secondBottom
      topFirst := data.layerCutPortEquivIdentity layer firstTop
      topSecond := data.layerCutPortEquivIdentity layer secondTop
      bottomFirst_mem := firstBottomMem
      bottomSecond_mem := secondBottomMem
      topFirst_mem := firstTopMem
      topSecond_mem := secondTopMem
      bottomFirst_ne_second := ?_
      topFirst_ne_second := ?_
      first_serial := ⟨firstBottomMem, firstTopMem,
        ownerEquality firstBottom firstTop original.first_serial.2.2⟩
      second_serial := ⟨secondBottomMem, secondTopMem,
        ownerEquality secondBottom secondTop original.second_serial.2.2⟩
      bottom_exhaustive := exhaustive .bottom firstBottom secondBottom original.bottom_exhaustive
      top_exhaustive := exhaustive .top firstTop secondTop original.top_exhaustive }
  · intro equal
    exact original.bottomFirst_ne_second (congrArg Subtype.val
      ((data.layerCutPortEquivIdentity layer).injective equal))
  · intro equal
    exact original.topFirst_ne_second (congrArg Subtype.val
      ((data.layerCutPortEquivIdentity layer).injective equal))

/-- BOTH slots on BOTH sides read the original velocity at the original
ordered edge. Arbitrary synthetic-empty values do not enter these readers. -/
theorem slot_velocities
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (emptyVelocity : data.LayerEmptyEdge layer → Velocity d)
    (atom : (data.layerCutMoleculeData wellFormed layer).incidence.Atom) (slot : Fin 2) :
    let family := presentationFamily data wellFormed layer presentations
    let v := cutVelocity data wellFormed layer velocity emptyVelocity
    let original := ((data.layerCutAtomEquivIdentity layer).symm atom).1
    v ((family atom).bottomEdgeAtSlot slot) =
        velocity ((presentations original).bottomEdgeAtSlot slot) ∧
      v ((family atom).topEdgeAtSlot slot) =
        velocity ((presentations original).topEdgeAtSlot slot) := by
  let output := (data.layerCutMoleculeData wellFormed layer).incidence
  have portRead (port : output.Port) :
      cutVelocity data wellFormed layer velocity emptyVelocity (output.portEdge port) =
        velocity (data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm port).1) := by
    obtain ⟨original, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
    erw [layerCutRawIncidence_portEdge_naming]
    simp only [cutVelocity, Equiv.symm_apply_apply, layerPortCutEdge]
  dsimp only
  fin_cases slot
  · constructor
    · erw [bottomEdgeAtSlot_zero, bottomEdgeAtSlot_zero, portRead]
      simp only [presentationFamily, Equiv.symm_apply_apply]
    · erw [topEdgeAtSlot_zero, topEdgeAtSlot_zero, portRead]
      simp only [presentationFamily, Equiv.symm_apply_apply]
  · constructor
    · erw [bottomEdgeAtSlot_one, bottomEdgeAtSlot_one, portRead]
      simp only [presentationFamily, Equiv.symm_apply_apply]
    · erw [topEdgeAtSlot_one, topEdgeAtSlot_one, portRead]
      simp only [presentationFamily, Equiv.symm_apply_apply]

/-- The constructed layer family and literal velocity map preserve energy,
O-slot copying, the selected ORIGINAL incoming product, and the atom count.
No target presentation, alignment or energy hypothesis is supplied. -/
theorem local_energy_O_copy_and_original_product
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (emptyVelocity : data.LayerEmptyEdge layer → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oCopy : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot)) :
    let output := (data.layerCutMoleculeData wellFormed layer).incidence
    let family := presentationFamily data wellFormed layer presentations
    let v := cutVelocity data wellFormed layer velocity emptyVelocity
    (∀ atom : output.Atom,
      ‖v ((family atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((family atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖v ((family atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((family atom).topEdgeAtSlot 1)‖ ^ 2) ∧
    (∀ atom : output.Atom, output.atomKind atom = .O → ∀ slot : Fin 2,
      v ((family atom).bottomEdgeAtSlot slot) = v ((family atom).topEdgeAtSlot slot)) ∧
    (∏ atom : output.Atom,
      (1 + ‖v ((family atom).bottomEdgeAtSlot 0) - v ((family atom).bottomEdgeAtSlot 1)‖)) =
      (∏ atom ∈ data.layers.atomsAt layer,
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ∧
    output.atomCount = (data.layers.atomsAt layer).card := by
  let output := (data.layerCutMoleculeData wellFormed layer).incidence
  let family := presentationFamily data wellFormed layer presentations
  let v := cutVelocity data wellFormed layer velocity emptyVelocity
  let names : output.Atom ≃ ↥(data.layers.atomsAt layer) :=
    (data.layerCutAtomEquivIdentity layer).symm
  have bottom (atom : output.Atom) (slot : Fin 2) :
      v ((family atom).bottomEdgeAtSlot slot) =
        velocity ((presentations (names atom).1).bottomEdgeAtSlot slot) :=
    (slot_velocities data wellFormed layer presentations velocity emptyVelocity atom slot).1
  have top (atom : output.Atom) (slot : Fin 2) :
      v ((family atom).topEdgeAtSlot slot) =
        velocity ((presentations (names atom).1).topEdgeAtSlot slot) :=
    (slot_velocities data wellFormed layer presentations velocity emptyVelocity atom slot).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro atom
    change ‖v _‖ ^ 2 + ‖v _‖ ^ 2 = ‖v _‖ ^ 2 + ‖v _‖ ^ 2
    rw [bottom, bottom, top, top]
    exact localEnergy (names atom).1
  · intro atom kind slot
    change v _ = v _
    rw [bottom, top]
    exact oCopy (names atom).1 kind slot
  · change (∏ atom : output.Atom,
        (1 + ‖v ((family atom).bottomEdgeAtSlot 0) - v ((family atom).bottomEdgeAtSlot 1)‖)) = _
    calc
      _ = ∏ atom : ↥(data.layers.atomsAt layer),
          (1 + ‖velocity ((presentations atom.1).bottomEdgeAtSlot 0) -
            velocity ((presentations atom.1).bottomEdgeAtSlot 1)‖) := by
        refine Fintype.prod_equiv names _ _ ?_
        intro atom
        rw [bottom, bottom]
      _ = _ := Finset.prod_coe_sort (data.layers.atomsAt layer)
        (fun atom : data.incidence.Atom =>
          1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)
  · change Fintype.card ↥(data.layers.atomsAt layer) = (data.layers.atomsAt layer).card
    exact Fintype.card_coe _

end

end Boltzmann.Molecule.ActualLayerVelocityTransport
