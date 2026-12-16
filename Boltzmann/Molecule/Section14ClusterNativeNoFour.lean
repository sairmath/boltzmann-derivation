module

public import Boltzmann.Molecule.Section14ClusterNativeBoundary
public import Boltzmann.Molecule.Section14ClusterNativeState
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular
public import Boltzmann.Molecule.Cutting.Prop122Down

/-!
# Every actual nonempty Choice 2 cluster DOWN block has zero Four count

The actual free output is connected and contains its produced degree-three
atom. A positive Four counter would force this same molecule to be full,
contradicting that atom. The counter belongs to the supplied execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

private theorem no_four_of_three (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (noBottom : data.incidence.NoCBottomFixedEnd)
    (three : ∃ a : data.incidence.Atom, data.incidence.degreeIn Finset.univ a = 3)
    {fin : DownState data.incidence} {t f pair : ℕ}
    (run : data.incidence.DownCountedRun data.incidence.initialDownState fin t f pair) : f = 0 := by
  let M := data.incidence
  have invariant : M.DownInvariant M.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  by_contra positive
  have full := M.downIsFull_of_countFour_pos wf.linePathWellFormed wf.parentAcyclic regular
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts connected run invariant
    (M.monoDownProperty_initialDownState noBottom) (Nat.pos_of_ne_zero positive)
  obtain ⟨a, degree⟩ := three
  have four := (M.forall_degree_eq_four_iff_isFull wf.linePathWellFormed wf.parentAcyclic
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts).mpr full a
  rw [M.degreeIn_univ_eq_degree wf.linePathWellFormed wf.parentAcyclic, four] at degree
  omega

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The Four counter vanishes for every supplied native DOWN execution on
the literal nonempty cluster free output; no run is replaced. -/
theorem native_piece_four_count_zero (cluster : M.data.incidence.DeletedCluster)
    (nonempty : (piece M member cluster).Nonempty) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ {fin : DownState free.incidence} {t f pair : ℕ},
      free.incidence.DownCountedRun free.incidence.initialDownState fin t f pair → f = 0 := by
  intro data wf S A fixed wfFixed atoms B free fin t f pair run
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have regularFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have three : ∃ a : free.incidence.Atom, free.incidence.degreeIn Finset.univ a = 3 := by
    by_cases atRoot : cluster = definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)
    · subst cluster
      obtain ⟨a, _, degree, _⟩ := native_root_piece_degrees M member hasAtom nonempty
      exact ⟨a, degree⟩
    · obtain ⟨a, _, degree, _⟩ := native_nonroot_piece_degrees M member hasAtom cluster atRoot
      exact ⟨a, degree⟩
  exact no_four_of_three free (generalCutOutputData_wellFormed fixed wfFixed B true)
    (generalCutOutputData_isRegular fixed wfFixed B regularFixed true)
    (native_piece_connected M member hasAtom cluster) (native_piece_no_c_bottom M member hasAtom cluster) three run

end
end Boltzmann.Molecule.Section14ClusterPieces
