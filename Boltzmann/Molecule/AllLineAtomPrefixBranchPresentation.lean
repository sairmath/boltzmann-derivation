module

public import Boltzmann.Molecule.AllLineAtomPrefixRawIncidence
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate

/-!
# Actual ordered atom presentations on the all-line raw prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(1),(2),(5a),
Definition 7.3(1),(2) and Remark 7.4, printed pages 25--26 and 64--65.
Each retained atom keeps the original two ORDERED serial branches. Its
four original presented ports are retained because they are based at that
atom, and the actual finite port naming maps them into the raw prefix.

Membership and side readers, injective naming and original pointwise
exhaustivity prove every field of the target presentation. Seriality
uses the unchanged original particle-line owners. No new choice of local
partners, simultaneous swap or supplied target alignment is introduced.

The family is defined directly at every actual target atom using its
literal inverse atom name. The final reader gives the original C/O kind
and all four inverse port values. These formulas retain shared edge
identities through the existing raw port-to-edge naming map.

No source or target well-formedness, descendant closure, phase/contact,
layer, lifespan, initial-link endpoint or history-oracle premise is needed.
Synthetic empty edges have no presented ports. This constructs actual
local coordinates, not a physical reduction or prescribed trajectory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The actual raw-prefix presentation family, with each original branch
order transported through the literal retained-port naming. -/
def allLineAtomPrefixBranchPresentationFamily (data : MoleculeData)
    (selected : AtomSubmolecule data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    (data.allLineAtomPrefixRawIncidence selected).Definition73AtomBranchPresentationFamily := by
  intro atom
  let originalAtom := (data.allLineAtomPrefixAtomEquivIdentity selected).symm atom
  let original := presentations originalAtom.1
  let retained (port : data.incidence.Port)
      (atAtom : data.incidence.portAtom port = originalAtom.1) :
      RetainedSubmoleculePort data selected :=
    ⟨port, by rw [atAtom]; exact originalAtom.2⟩
  let firstBottom := retained original.bottomFirst
    ((data.incidence.mem_bottomPortsAt originalAtom.1 _).mp original.bottomFirst_mem).1
  let secondBottom := retained original.bottomSecond
    ((data.incidence.mem_bottomPortsAt originalAtom.1 _).mp original.bottomSecond_mem).1
  let firstTop := retained original.topFirst
    ((data.incidence.mem_topPortsAt originalAtom.1 _).mp original.topFirst_mem).1
  let secondTop := retained original.topSecond
    ((data.incidence.mem_topPortsAt originalAtom.1 _).mp original.topSecond_mem).1
  have membership (side : Side) (port : RetainedSubmoleculePort data selected)
      (member : port.1 ∈ data.incidence.portsAtAtomOnSide originalAtom.1 side) :
      data.allLineAtomPrefixPortEquivIdentity selected port ∈
        (data.allLineAtomPrefixRawIncidence selected).portsAtAtomOnSide atom side := by
    have source := (data.incidence.mem_portsAtAtomOnSide originalAtom.1 side port.1).mp member
    apply ((data.allLineAtomPrefixRawIncidence selected).mem_portsAtAtomOnSide atom side _).mpr
    rw [allLineAtomPrefixRawIncidence_portAtom_naming,
      allLineAtomPrefixRawIncidence_portSide_naming]
    refine ⟨?_, source.2⟩
    have atAtom : port.atom = originalAtom := Subtype.ext source.1
    exact (congrArg (data.allLineAtomPrefixAtomEquivIdentity selected) atAtom).trans
      ((data.allLineAtomPrefixAtomEquivIdentity selected).apply_symm_apply atom)
  have owner (port : RetainedSubmoleculePort data selected) :
      (data.allLineAtomPrefixRawIncidence selected).lineOfEdge
          ((data.allLineAtomPrefixRawIncidence selected).portEdge
            (data.allLineAtomPrefixPortEquivIdentity selected port)) =
        data.incidence.lineOfEdge (data.incidence.portEdge port.1) := by
    rw [allLineAtomPrefixRawIncidence_portEdge_naming,
      allLineAtomPrefixRawIncidence_lineOfEdge_naming]
    rfl
  have exhaustive (side : Side) (first second : RetainedSubmoleculePort data selected)
      (sourceExhaustive : ∀ port : data.incidence.Port,
        port ∈ data.incidence.portsAtAtomOnSide originalAtom.1 side →
          port = first.1 ∨ port = second.1) :
      ∀ port : (data.allLineAtomPrefixRawIncidence selected).Port,
        port ∈ (data.allLineAtomPrefixRawIncidence selected).portsAtAtomOnSide atom side →
          port = data.allLineAtomPrefixPortEquivIdentity selected first ∨
            port = data.allLineAtomPrefixPortEquivIdentity selected second := by
    intro targetPort member
    obtain ⟨port, rfl⟩ := (data.allLineAtomPrefixPortEquivIdentity selected).surjective targetPort
    have source := ((data.allLineAtomPrefixRawIncidence selected).mem_portsAtAtomOnSide
      atom side _).mp member
    rw [allLineAtomPrefixRawIncidence_portAtom_naming,
      allLineAtomPrefixRawIncidence_portSide_naming] at source
    have atAtom : port.atom = originalAtom :=
      (data.allLineAtomPrefixAtomEquivIdentity selected).injective
        (source.1.trans
          ((data.allLineAtomPrefixAtomEquivIdentity selected).apply_symm_apply atom).symm)
    have sourceMember : port.1 ∈ data.incidence.portsAtAtomOnSide originalAtom.1 side :=
      (data.incidence.mem_portsAtAtomOnSide originalAtom.1 side port.1).mpr
        ⟨congrArg Subtype.val atAtom, source.2⟩
    rcases sourceExhaustive port.1 sourceMember with firstEq | secondEq
    · exact Or.inl (congrArg (data.allLineAtomPrefixPortEquivIdentity selected)
        (Subtype.ext firstEq))
    · exact Or.inr (congrArg (data.allLineAtomPrefixPortEquivIdentity selected)
        (Subtype.ext secondEq))
  have firstBottomMem := membership .bottom firstBottom original.bottomFirst_mem
  have secondBottomMem := membership .bottom secondBottom original.bottomSecond_mem
  have firstTopMem := membership .top firstTop original.topFirst_mem
  have secondTopMem := membership .top secondTop original.topSecond_mem
  refine
    { bottomFirst := data.allLineAtomPrefixPortEquivIdentity selected firstBottom
      bottomSecond := data.allLineAtomPrefixPortEquivIdentity selected secondBottom
      topFirst := data.allLineAtomPrefixPortEquivIdentity selected firstTop
      topSecond := data.allLineAtomPrefixPortEquivIdentity selected secondTop
      bottomFirst_mem := firstBottomMem
      bottomSecond_mem := secondBottomMem
      topFirst_mem := firstTopMem
      topSecond_mem := secondTopMem
      bottomFirst_ne_second := ?_
      topFirst_ne_second := ?_
      first_serial := ⟨firstBottomMem, firstTopMem, ?_⟩
      second_serial := ⟨secondBottomMem, secondTopMem, ?_⟩
      bottom_exhaustive := exhaustive .bottom firstBottom secondBottom original.bottom_exhaustive
      top_exhaustive := exhaustive .top firstTop secondTop original.top_exhaustive }
  · intro equal
    exact original.bottomFirst_ne_second (congrArg Subtype.val
      ((data.allLineAtomPrefixPortEquivIdentity selected).injective equal))
  · intro equal
    exact original.topFirst_ne_second (congrArg Subtype.val
      ((data.allLineAtomPrefixPortEquivIdentity selected).injective equal))
  · exact (owner firstBottom).trans (original.first_serial.2.2.trans (owner firstTop).symm)
  · exact (owner secondBottom).trans (original.second_serial.2.2.trans (owner secondTop).symm)

/-- Exact kind and ordered four-port readers at EVERY actual target atom.
The inverse atom and port names are the original fixed carrier maps, not
an independently supplied alignment or presentation comparison. -/
theorem allLineAtomPrefixBranchPresentationFamily_readers (data : MoleculeData)
    (selected : AtomSubmolecule data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (data.allLineAtomPrefixRawIncidence selected).Atom) :
    (data.allLineAtomPrefixRawIncidence selected).atomKind atom =
        data.incidence.atomKind
          ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1 ∧
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm
        ((data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).bottomFirst)).1 =
          (presentations ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1).bottomFirst ∧
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm
        ((data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).bottomSecond)).1 =
          (presentations ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1).bottomSecond ∧
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm
        ((data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).topFirst)).1 =
          (presentations ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1).topFirst ∧
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm
        ((data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).topSecond)).1 =
          (presentations ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1).topSecond := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [allLineAtomPrefixBranchPresentationFamily, Equiv.symm_apply_apply]

end

end Boltzmann.Molecule.MoleculeData
