module

public import Boltzmann.Molecule.Definition93OriginalComponentThirtyThreeBFixedGeometry
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# Exhaustive intrinsic serial cases of an original complete {33B} component


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 79--82.
The actual canonical complete component has one parent-top fixed port,
one child-bottom fixed port, and one genuine oriented bond. Uniqueness
of the fixed-end ports and of each bond-side port reduces every original
fixed/bond comparison to the two actual endpoint comparisons. Their two
serial flags give the four literal global predicates consumed by the
existing component geometry theorems.

No branch presentation, serial-case premise, fixed shape, no-empty premise
or supplied unique bond is used. All atoms, ports, sides and edge forms
belong to the SAME complete canonical component. This is only a finite
intrinsic geometric case split, not a source or physical-output assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentSerialCaseExhaustion

/-- Every actual complete {33B} C-component with seven original edges
satisfies one of the four possible serial-flag patterns, expressed as the
exhaustive disjunction of the existing intrinsic case premises. -/
theorem original_serial_cases_exhaustive
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (shape : (componentRestrictionData
      source wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : (componentRestrictionData
      source wellFormed {component}).IsCMolecule)
    (seven : (componentRestrictionData
      source wellFormed {component}).incidence.edgeCount = 7) :
    let target := componentRestrictionData source wellFormed {component}
    (∀ fixed bondPort : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
      target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
      target.incidence.portAtom fixed = target.incidence.portAtom bondPort →
      target.incidence.SerialPortsAt fixed bondPort) ∨
    (∀ fixed bondPort : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
      target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
      target.incidence.portAtom fixed = target.incidence.portAtom bondPort →
      (target.incidence.SerialPortsAt fixed bondPort ↔
        target.incidence.portSide fixed = .top)) ∨
    (∀ fixed bondPort : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
      target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
      target.incidence.portAtom fixed = target.incidence.portAtom bondPort →
      (target.incidence.SerialPortsAt fixed bondPort ↔
        target.incidence.portSide fixed = .bottom)) ∨
    (∀ fixed bondPort : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
      target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
      ¬ target.incidence.SerialPortsAt fixed bondPort) := by
  classical
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨F, G, bond, fixedF, fixedG, different, _exhaustive, parent, uniqueBond,
      fixedFAtom, fixedGAtom, fixedFForm, fixedGForm, fixedFSide, fixedGSide,
      _fixedDifferent, fixedCarrier⟩ :=
    OriginalComponentThirtyThreeBFixedGeometry.exists_original_parent_bond_and_fixed_carrier
      source wellFormed component shape allC seven
  obtain ⟨bottomPort, topPort, bottomAtom, bottomSide, bottomEdge,
      topAtom, topSide, topEdge⟩ := target.incidence.exists_ports_of_parentVia parent
  have fixedPorts : ∀ fixed : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
      fixed = fixedF ∨ fixed = fixedG := by
    intro fixed fixedForm
    have fixedMember : target.incidence.portEdge fixed ∈ target.incidence.fixedEndEdges :=
      (target.incidence.mem_fixedEndEdges _).mpr fixedForm
    rcases (fixedCarrier _).mp fixedMember with firstEdge | secondEdge
    · exact Or.inl (target.incidence.nonemptyEnd_unique_port
        targetWellFormed.linePathWellFormed fixedFForm firstEdge rfl)
    · exact Or.inr (target.incidence.nonemptyEnd_unique_port
        targetWellFormed.linePathWellFormed fixedGForm secondEdge rfl)
  have bondPorts : ∀ bondPort : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
      bondPort = bottomPort ∨ bondPort = topPort := by
    intro bondPort bondForm
    have bondEdge : target.incidence.portEdge bondPort = bond :=
      uniqueBond _ bondForm
    cases side : target.incidence.portSide bondPort with
    | bottom =>
        exact Or.inl (target.incidence.port_eq_of_portEdge_of_portSide
          targetWellFormed.linePathWellFormed bondEdge side bottomEdge bottomSide)
    | top =>
        exact Or.inr (target.incidence.port_eq_of_portEdge_of_portSide
          targetWellFormed.linePathWellFormed bondEdge side topEdge topSide)
  have localPair : ∀ fixed bondPort : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
      target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
      target.incidence.portAtom fixed = target.incidence.portAtom bondPort →
      (fixed = fixedF ∧ bondPort = bottomPort) ∨
        (fixed = fixedG ∧ bondPort = topPort) := by
    intro fixed bondPort fixedForm bondForm sameAtom
    rcases fixedPorts fixed fixedForm with rfl | rfl <;>
      rcases bondPorts bondPort bondForm with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim (different (fixedFAtom.symm.trans (sameAtom.trans topAtom)))
    · exact False.elim (different ((fixedGAtom.symm.trans (sameAtom.trans bottomAtom)).symm))
    · exact Or.inr ⟨rfl, rfl⟩
  by_cases firstSerial : target.incidence.SerialPortsAt fixedF bottomPort
  · by_cases secondSerial : target.incidence.SerialPortsAt fixedG topPort
    · refine Or.inl ?_
      intro fixed bondPort fixedForm bondForm sameAtom
      rcases localPair fixed bondPort fixedForm bondForm sameAtom with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact firstSerial
      · exact secondSerial
    · refine Or.inr (Or.inl ?_)
      intro fixed bondPort fixedForm bondForm sameAtom
      rcases localPair fixed bondPort fixedForm bondForm sameAtom with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => fixedFSide, fun _ => firstSerial⟩
      · constructor
        · intro serial
          exact False.elim (secondSerial serial)
        · intro side
          have impossible := fixedGSide.symm.trans side
          cases impossible
  · by_cases secondSerial : target.incidence.SerialPortsAt fixedG topPort
    · refine Or.inr (Or.inr (Or.inl ?_))
      intro fixed bondPort fixedForm bondForm sameAtom
      rcases localPair fixed bondPort fixedForm bondForm sameAtom with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · constructor
        · intro serial
          exact False.elim (firstSerial serial)
        · intro side
          have impossible := fixedFSide.symm.trans side
          cases impossible
      · exact ⟨fun _ => fixedGSide, fun _ => secondSerial⟩
    · refine Or.inr (Or.inr (Or.inr ?_))
      intro fixed bondPort fixedForm bondForm serial
      rcases localPair fixed bondPort fixedForm bondForm serial.1 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact firstSerial serial
      · exact secondSerial serial

end Boltzmann.Molecule.OriginalComponentSerialCaseExhaustion
