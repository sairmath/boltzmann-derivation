module

public import Boltzmann.Molecule.LayerCutMolecule

/-!
# Actual temporal-cut O-atoms and complete bottom-port pairs

The original layer O-atoms and their complete bottom-port fibers are
equivalent to the actual cut carriers through the fixed atom and port
namings. The actual line owner of each bottom branch commutes with the
fixed line naming. An exhaustive pair transports as a whole unordered
pair, without identifying the orders of separately chosen presentations.
No auxiliary forest or representative qualification is assumed.

Source: Definitions 3.10--3.11, printed pages 28--29; Definition 3.20,
pages 31--32; and the layer merge around (5.88), pages 57--58, of the
locked arXiv:2408.07818v3 paper. This is a structural carrier bridge,
not a qualification or full equation-(5.88) theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Every original O-atom in the selected physical layer names exactly one
actual O-atom of the constructed cut, with no atom omitted. -/
def layerCutOAtomEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.LayerOAtom layer ≃
      (data.layerCutMoleculeData h layer).LayerOAtom (data.layerCutSoleLayer layer) where
  toFun atom := ⟨⟨data.layerCutAtomEquivIdentity layer
    ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩, by
      change (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).atomKind
        (data.layerCutAtomEquivIdentity layer _) = .O
      rw [data.layerCutRawIncidence_atomKind_naming]
      exact atom.1.2⟩, rfl⟩
  invFun atom := ⟨⟨((data.layerCutAtomEquivIdentity layer).symm atom.1.1).1, by
    have naming := data.layerCutRawIncidence_atomKind_naming h layer
      (data.layerCutInitialLinkCount layer)
      ((data.layerCutAtomEquivIdentity layer).symm atom.1.1)
    rw [Equiv.apply_symm_apply] at naming
    exact naming.symm.trans atom.1.2⟩,
    (data.layers.mem_atomsAt layer _).mp
      ((data.layerCutAtomEquivIdentity layer).symm atom.1.1).2⟩
  left_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    change ((data.layerCutAtomEquivIdentity layer).symm
      (data.layerCutAtomEquivIdentity layer
        ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩)).1 = atom.1.1
    exact congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).symm_apply_apply
      ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩)
  right_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    exact (data.layerCutAtomEquivIdentity layer).apply_symm_apply _

/-- Forward O-atom transport is the already fixed finite atom naming. -/
@[simp] theorem layerCutOAtomEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) :
    (data.layerCutOAtomEquiv h layer atom).1.1 =
      data.layerCutAtomEquivIdentity layer
        ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩ := rfl

/-- The inverse O-atom map uses the complete actual atom decoder. -/
@[simp] theorem layerCutOAtomEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : (data.layerCutMoleculeData h layer).LayerOAtom (data.layerCutSoleLayer layer)) :
    ((data.layerCutOAtomEquiv h layer).symm atom).1.1 =
      ((data.layerCutAtomEquivIdentity layer).symm atom.1.1).1 := rfl

/-- The complete bottom-port fiber of an actual O-atom is transported
through the literal side fiber and the actual raw side-fiber equivalence. -/
def layerCutOBottomPortEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) :
    data.ExactLayerOBottomPort layer atom ≃
      (data.layerCutMoleculeData h layer).ExactLayerOBottomPort
        (data.layerCutSoleLayer layer) (data.layerCutOAtomEquiv h layer atom) :=
  (data.layerPortAtomSideFiberEquiv layer
    ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩ .bottom).symm.trans
      (data.layerCutRawAtomSidePortFiberEquiv h layer (data.layerCutInitialLinkCount layer)
        ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩ .bottom).symm

/-- Every transported bottom port uses the same fixed naming of its
actual original port, not a new choice of either branch. -/
@[simp] theorem layerCutOBottomPortEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) (port : data.ExactLayerOBottomPort layer atom) :
    (data.layerCutOBottomPortEquiv h layer atom port).1 =
      data.layerCutPortEquivIdentity layer
        (((data.layerPortAtomSideFiberEquiv layer
          ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩ .bottom).symm port).1) := rfl

/-- Inverse bottom-port transport recovers the actual original raw port. -/
@[simp] theorem layerCutOBottomPortEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer)
    (port : (data.layerCutMoleculeData h layer).ExactLayerOBottomPort
      (data.layerCutSoleLayer layer) (data.layerCutOAtomEquiv h layer atom)) :
    ((data.layerCutOBottomPortEquiv h layer atom).symm port).1 =
      ((data.layerCutPortEquivIdentity layer).symm port.1).1 := rfl

/-- The actual owner of every transported bottom port is the fixed naming
of the original occurring line, including both ports separately. -/
theorem layerCutOBottomPortEquiv_lineOfEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) (port : data.ExactLayerOBottomPort layer atom) :
    (data.layerCutMoleculeData h layer).incidence.lineOfEdge
      ((data.layerCutMoleculeData h layer).incidence.portEdge
        (data.layerCutOBottomPortEquiv h layer atom port).1) =
      data.layerCutLineEquivIdentity layer
        (data.exactLayerLineOfAtomOnLine h layer atom.1.1 atom.2
          (data.incidence.lineOfEdge (data.incidence.portEdge port.1))
          (data.atomOnLine_lineOfEdge_portEdge port.2)) := by
  rw [data.layerCutOBottomPortEquiv_val]
  change (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).lineOfEdge
    ((data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portEdge _) = _
  rw [data.layerCutRawIncidence_portEdge_naming,
    data.layerCutRawIncidence_lineOfEdge_naming, data.layerCutEdgeLine_port]
  apply congrArg (data.layerCutLineEquivIdentity layer)
  exact Subtype.ext rfl

/-- An entire exhaustive original bottom-port presentation transports to
an exhaustive presentation of the actual cut atom, preserving both ports. -/
def layerCutBottomPortPairOfPair (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer)
    (pair : data.incidence.BottomPortPair atom.1.1) :
    (data.layerCutMoleculeData h layer).incidence.BottomPortPair
      (data.layerCutOAtomEquiv h layer atom).1.1 where
  first := (data.layerCutOBottomPortEquiv h layer atom
    ⟨pair.first, pair.first_mem⟩).1
  second := (data.layerCutOBottomPortEquiv h layer atom
    ⟨pair.second, pair.second_mem⟩).1
  first_ne_second := by
    intro equal
    apply pair.first_ne_second
    exact congrArg Subtype.val
      ((data.layerCutOBottomPortEquiv h layer atom).injective (Subtype.ext equal))
  exact_ports := by
    ext port
    constructor
    · intro member
      let original := (data.layerCutOBottomPortEquiv h layer atom).symm ⟨port, member⟩
      rcases pair.eq_first_or_eq_second original.2 with first | second
      · apply Finset.mem_insert.mpr
        left
        have equal : original = ⟨pair.first, pair.first_mem⟩ := Subtype.ext first
        have image := congrArg (data.layerCutOBottomPortEquiv h layer atom) equal
        simpa only [original, Equiv.apply_symm_apply] using congrArg Subtype.val image
      · apply Finset.mem_insert.mpr
        right
        apply Finset.mem_singleton.mpr
        have equal : original = ⟨pair.second, pair.second_mem⟩ := Subtype.ext second
        have image := congrArg (data.layerCutOBottomPortEquiv h layer atom) equal
        simpa only [original, Equiv.apply_symm_apply] using congrArg Subtype.val image
    · intro member
      rcases Finset.mem_insert.mp member with first | second
      · rw [first]
        exact (data.layerCutOBottomPortEquiv h layer atom
          ⟨pair.first, pair.first_mem⟩).2
      · rw [Finset.mem_singleton.mp second]
        exact (data.layerCutOBottomPortEquiv h layer atom
          ⟨pair.second, pair.second_mem⟩).2

/-- Transport of the whole unordered bottom-port pair agrees with any
actual exhaustive target presentation. No ordering of chosen ports is assumed. -/
theorem layerCutOBottomPortPair_map (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer)
    (sourcePair : data.incidence.BottomPortPair atom.1.1)
    (targetPair : (data.layerCutMoleculeData h layer).incidence.BottomPortPair
      (data.layerCutOAtomEquiv h layer atom).1.1) :
    Sym2.map (data.layerCutOBottomPortEquiv h layer atom)
      (Sym2.mk (⟨sourcePair.first, sourcePair.first_mem⟩ : data.ExactLayerOBottomPort layer atom)
        ⟨sourcePair.second, sourcePair.second_mem⟩) =
      Sym2.mk
        (⟨targetPair.first, targetPair.first_mem⟩ :
          (data.layerCutMoleculeData h layer).ExactLayerOBottomPort
            (data.layerCutSoleLayer layer) (data.layerCutOAtomEquiv h layer atom))
        ⟨targetPair.second, targetPair.second_mem⟩ := by
  exact (data.layerCutMoleculeData h layer).exactLayerOBottomPortPair_sym2_eq
    (data.layerCutSoleLayer layer) (data.layerCutOAtomEquiv h layer atom)
    (data.layerCutBottomPortPairOfPair h layer atom sourcePair) targetPair

end

end Boltzmann.Molecule.MoleculeData
