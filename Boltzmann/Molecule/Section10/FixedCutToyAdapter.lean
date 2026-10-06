module

public import Boltzmann.Molecule.Section10.FixedCutFullComponents
public import Boltzmann.Molecule.Cutting.ToyCutFixedFullComponents
public import Boltzmann.Molecule.Cutting.ToyCutEmptyOutputs
public import Boltzmann.Molecule.Cutting.ToyWholeAtomComponents

/-!
# Remark 10.6 and the existing standalone C-cut output

For C-molecules, the existing standalone output realizes the general
ov-cut remainder readers port by port and bond by bond. Its native complete
component carrier has no atom-free exceptions: all original empty edges
are assigned to the free output, as already proved in ToyCutEmptyOutputs.
The native-component theorem below uses the explicit atom/component
equivalence and the existing literal original-atom component map.

The port and bond realization theorems explicitly require `IsCMolecule`.
The general O-atom result is the preceding cut-state theorem; this module
does not claim that the C-cut assembler realizes whole-ov-segment cutting
in the presence of O-atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The existing actual fixed output reads the general cut-state form at
the same original port, under the source-required C-only restriction. -/
theorem section10_toyFixedOutput_portForm (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (A : Finset data.incidence.Atom)
    (p : (data.toyCutOutput hdata A false).incidence.Port) :
    (data.toyCutOutput hdata A false).incidence.edgeForm
        ((data.toyCutOutput hdata A false).incidence.portEdge p) =
      data.incidence.portForm Aᶜ (data.toyCutOutputPorts hdata A false p).val := by
  let M := data.incidence
  let q := (data.toyCutOutputPorts hdata A false p).val
  have hq : M.portAtom q ∈ Aᶜ := by
    exact Finset.mem_compl.mpr (of_decide_eq_false
      (data.toyCutOutputPorts hdata A false p).property)
  rw [data.toyCutOutput_port_edgeForm]
  change (if M.ToyCutCrosses A (M.portEdge q) then .nonemptyEnd .fixed
    else M.edgeForm (M.portEdge q)) = M.portForm Aᶜ q
  rw [← M.toyCutCrosses_compl,
    M.toyCutCrosses_iff_not_intact_of_mem hC hq]
  unfold RawIncidence.portForm
  rw [hC (M.portAtom q)]
  split <;> simp_all

/-- Under the same C-only restriction, the genuine standalone bond graph
is precisely the general intact-ov-segment reader on decoded atoms. -/
theorem section10_toyFixedOutput_bondAdjacent_iff (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (A : Finset data.incidence.Atom)
    (a b : (data.toyCutOutput hdata A false).incidence.Atom) :
    (data.toyCutOutput hdata A false).incidence.BondAdjacent a b ↔
      data.incidence.Section10FixedCutAdjacent Aᶜ
        (data.toyCutOutputAtoms hdata A false a).val
        (data.toyCutOutputAtoms hdata A false b).val := by
  have ha : (data.toyCutOutputAtoms hdata A false a).val ∈ Aᶜ :=
    Finset.mem_compl.mpr (of_decide_eq_false
      (data.toyCutOutputAtoms hdata A false a).property)
  have hb : (data.toyCutOutputAtoms hdata A false b).val ∈ Aᶜ :=
    Finset.mem_compl.mpr (of_decide_eq_false
      (data.toyCutOutputAtoms hdata A false b).property)
  rw [RawIncidence.BondAdjacent, data.toyCutOutput_parent hdata A false,
    data.toyCutOutput_parent hdata A false]
  constructor
  · rintro (⟨e, hab⟩ | ⟨e, hba⟩)
    · exact ⟨e, data.incidence.toy_segmentIntact_of_parentVia
        hdata.linePathWellFormed hC hab ha hb, Or.inl hab⟩
    · exact ⟨e, data.incidence.toy_segmentIntact_of_parentVia
        hdata.linePathWellFormed hC hba hb ha, Or.inr hba⟩
  · rintro ⟨e, _, hab⟩
    exact hab.elim (fun h => Or.inl ⟨e, h⟩) (fun h => Or.inr ⟨e, h⟩)

/-- Every native complete component of the actual fixed output is an
atom-bearing bond component. The missing empty-edge classes are proved
absent by their existing exact allocation to the free output. -/
def section10_toyFixedOutput_componentEquiv (data : MoleculeData)
    (hdata : data.WellFormed) (A : Finset data.incidence.Atom) :
    (data.toyCutOutput hdata A false).incidence.BondComponent Finset.univ ≃
      (data.toyCutOutput hdata A false).incidence.MoleculeComponent :=
  (data.toyCutOutput hdata A false).toyWholeAtomComponentEquiv
    (data.toyCutOutput_wellFormed hdata A false)
    (data.incidence.toyCutOutput_fixed_emptyEndEdges A
      hdata.linePathWellFormed.emptyEndArity
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A))

/-- The native complete-component form of the existing standalone result.
Fullness is tested at exactly the atoms owned by the supplied actual
component. Their literal original images form a whole original full bond
component; no no-empty input or component enumeration is assumed. This
ordinary `toyCutOutput` graph statement is valid without `IsCMolecule`;
its interpretation as the physical ov-cut uses the C-only adapters above. -/
theorem section10_toyFixedOutput_full_component_original (data : MoleculeData)
    (hdata : data.WellFormed) (A : Finset data.incidence.Atom)
    (c : (data.toyCutOutput hdata A false).incidence.MoleculeComponent)
    (hfull : ∀ a : (data.toyCutOutput hdata A false).incidence.Atom,
      (data.toyCutOutput hdata A false).incidence.moleculeComponentOfAtom
        (data.toyCutOutput_wellFormed hdata A false).atomsHaveTwoBottomPorts a = c →
      (data.toyCutOutput hdata A false).incidence.degreeIn Finset.univ a = 4) :
    ∃ original : data.incidence.BondComponent Finset.univ,
      ((data.toyCutOutput hdata A false).incidence.toyBondComponentAtoms Finset.univ
        ((data.section10_toyFixedOutput_componentEquiv hdata A).symm c)).image
          (fun a => (data.toyCutOutputAtoms hdata A false a).val) =
        data.incidence.toyBondComponentAtoms Finset.univ original ∧
      ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ original,
        data.incidence.degreeIn Finset.univ a = 4 := by
  let output := data.toyCutOutput hdata A false
  let eqv := data.section10_toyFixedOutput_componentEquiv hdata A
  have hfour : ∀ a ∈ output.incidence.toyBondComponentAtoms Finset.univ (eqv.symm c),
      output.incidence.degreeIn Finset.univ a = 4 := by
    intro a ha
    apply hfull a
    have hclass := (output.incidence.toy_mem_bondComponentAtoms Finset.univ
      (eqv.symm c) ⟨a, Finset.mem_univ _⟩).mp ha
    have howner := congrArg eqv hclass
    exact howner.trans (eqv.apply_symm_apply c)
  exact ⟨data.toyCutFixedComponentOriginal hdata A (eqv.symm c),
    data.toyCutFixed_full_component_atoms hdata A (eqv.symm c) hfour,
    data.toyCutFixed_full_component_original_full hdata A (eqv.symm c) hfour⟩

end
end Boltzmann.Molecule.MoleculeData
