module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNative
public import Boltzmann.Molecule.Cutting.Section15Select2MacroDegree

/-!
# Actual Option 1 free-macro common-source reader

Source: Definition 15.9 Option 1 and Proposition 15.10(1).
The complete actual free macro receives the existing original-coordinate
cut reader. Its port certificate and atom-time identity are constructed
from the original initial state map. Nothing is inferred from equal atom
counts or from an independently chosen support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Section15WeakReadPiece
noncomputable section
open Classical
variable {M : RawIncidence} {d : ℕ} {entry : Finset M.Atom × Finset M.Atom}
  {output : ToyCutReadOutput M d}

/-- Every actual retained atom reads the same original time. The witness
port is obtained from the original two-top-port structure. -/
theorem atom_time (certificate : M.Section15WeakReadPiece d entry output)
    (top : M.AtomsHaveTwoTopPorts) (a : M.AtomIn entry.2)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    (output.2 z).2 (certificate.liftAtom a) = z.2 a.val := by
  obtain ⟨p, member⟩ := Finset.card_pos.mp (by rw [M.card_topPortsAt top a.val]; decide)
  have atAtom := ((M.mem_topPortsAt a.val p).mp member).1
  have retained : M.portAtom p ∈ entry.2 := atAtom.symm ▸ a.property
  have mapped := certificate.liftPort_atom p retained
  have same : (⟨M.portAtom p, retained⟩ : M.AtomIn entry.2) = a := Subtype.ext atAtom
  rw [same] at mapped
  rw [← mapped]
  simpa only [atAtom] using certificate.liftPort_time p retained z

end
end Boltzmann.Molecule.RawIncidence.Section15WeakReadPiece

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

def section15OptionOneMacroRead (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (d : ℕ) : ToyCutReadOutput data.incidence d :=
  ⟨data.incidence.section15Select2Macro Finset.univ data.incidence.toyCutInitialStateMap wf A,
    data.toyCutOutputReader wf
      (data.incidence.toyCutStateSelection Finset.univ data.incidence.toyCutInitialStateMap A) true d⟩

def section15OptionOneMacroReadCertificate (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ) :
    data.incidence.Section15WeakReadPiece d (Finset.univ, A) (data.section15OptionOneMacroRead wf A d) where
  inside := Finset.subset_univ A
  map := data.incidence.toyCutStateFreeMap Finset.univ data.incidence.toyCutInitialStateMap
    wf.linePathWellFormed allC wf A (Finset.subset_univ A)
  port := data.incidence.toyCutStateFreeMap_reader_port Finset.univ data.incidence.toyCutInitialStateMap
    d id (fun _ _ => ⟨rfl, rfl⟩) wf.linePathWellFormed allC wf A (Finset.subset_univ A)

/-- Lifting the actual macro decoder returns the very same actual atom. -/
theorem section15OptionOneMacroRead_liftAtom (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ)
    (a : (data.section15OptionOneMacroRead wf A d).1.incidence.Atom) :
    (data.section15OptionOneMacroReadCertificate wf allC A d).liftAtom
      (data.incidence.section15Select2MacroAtomEquiv Finset.univ data.incidence.toyCutInitialStateMap
        wf.linePathWellFormed allC wf A (Finset.subset_univ A) a) = a := by
  simp only [Section15WeakReadPiece.liftAtom, section15OptionOneMacroReadCertificate,
    section15Select2MacroAtomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    section15Select2MacroMap]
  exact (data.incidence.toyCutStateFreeMap Finset.univ data.incidence.toyCutInitialStateMap
    wf.linePathWellFormed allC wf A (Finset.subset_univ A)).atoms.apply_symm_apply a

theorem section15OptionOneMacroRead_time (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ)
    (a : (data.section15OptionOneMacroRead wf A d).1.incidence.Atom)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((data.section15OptionOneMacroRead wf A d).2 z).2 a = z.2
      (data.incidence.section15Select2MacroAtomEquiv Finset.univ data.incidence.toyCutInitialStateMap
        wf.linePathWellFormed allC wf A (Finset.subset_univ A) a).val := by
  have time := (data.section15OptionOneMacroReadCertificate wf allC A d).atom_time
    wf.atomsHaveTwoTopPorts (data.incidence.section15Select2MacroAtomEquiv Finset.univ
      data.incidence.toyCutInitialStateMap wf.linePathWellFormed allC wf A (Finset.subset_univ A) a) z
  simpa only [data.section15OptionOneMacroRead_liftAtom wf allC A d a] using time

end
end Boltzmann.Molecule.MoleculeData
