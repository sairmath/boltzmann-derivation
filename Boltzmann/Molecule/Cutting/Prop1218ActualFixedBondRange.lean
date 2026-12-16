module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedBondEmbedding

/-!
# Exact surviving-bond range on the actual retained output

The literal native bond embedding has precisely the original bonds whose
maximal segments are intact in the current retained state. Construct each
reverse witness at its actual retained bottom port, using the fixed-output
port correspondence without a new edge or arbitrary representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The same literal bond embedding has exactly the current intact bonds
as its range. This is the edge correspondence needed for post-cut paths. -/
theorem p1218_actual_fixed_bond_embedding_range
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let native := (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∃ bonds : F.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b)) ∧
      (∀ b, (atoms (native.childAtom b)).val = hbond.childAtom (bonds b)) ∧
      (∀ b, (bonds b).val = data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) ∧
      (∀ original, (∃ b, bonds b = original) ↔ data.incidence.SegmentIntact S original.val) := by
  intro F native atoms ports
  let M := data.incidence
  obtain ⟨bonds, parents, children, literal, intact⟩ :=
    p1218_actual_fixed_bond_embedding data wf regular hbond S
  obtain ⟨corr, _, forms, _, sameIntact, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  obtain ⟨_, _, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  refine ⟨bonds, parents, children, literal, ?_⟩
  intro original
  constructor
  · rintro ⟨b, rfl⟩
    exact intact b
  · intro survives
    let p := hbond.portOnSide original .bottom
    have pEdge : M.portEdge p = original.val := hbond.portEdge_portOnSide original .bottom
    have pIntact : M.SegmentIntact S (M.portEdge p) := by rwa [pEdge]
    have retained : M.portAtom p ∈ S := pIntact (M.portAtom_mem_segmentAtoms p)
    have selected : decide (M.portAtom p ∈ Sᶜ) = false := by
      simp only [Finset.mem_compl, retained, not_true_eq_false, decide_false]
    let q := ports.symm ⟨p, selected⟩
    have decoded : (ports q).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
    have qIntact : M.SegmentIntact S (M.portEdge (ports q).val) := by rwa [decoded]
    have qBond : F.incidence.edgeForm (F.incidence.portEdge q) = .bond := by
      rw [forms q, sameIntact q qIntact]
      apply (M.portForm_eq_bond_iff S (ports q).val).mpr
      refine ⟨qIntact, ?_⟩
      rw [decoded, pEdge]
      exact original.property
    let b : F.incidence.BondEdge := ⟨F.incidence.portEdge q, qBond⟩
    have bottom : F.incidence.portSide q = .bottom := by
      rw [sides, decoded]
      exact hbond.portSide_portOnSide original .bottom
    have qSame : q = native.portOnSide b .bottom := native.eq_portOnSide b .bottom rfl bottom
    refine ⟨b, Subtype.ext ?_⟩
    rw [literal]
    change M.portEdge (ports (native.portOnSide b .bottom)).val = original.val
    rw [← qSame, decoded, pEdge]

end Boltzmann.Molecule.RawIncidence
