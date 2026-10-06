module

public import Boltzmann.Molecule.Section14GraftLinePath
public import Boltzmann.Molecule.Section14GraftParentAcyclic

/-! # Proposition 14.4: the complete first-layer original labeled graft molecule -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind)

/-- The first incoming particle is the whole graft's root particle. -/
def rootLine : (incidence branches kind).Line :=
  oldLine branches kind 0 (Section14GraftBranch.sourceLineEquiv (branches 0) (Section14GraftBranch.rootLine (branches 0)))

private def bounds : LayerBounds := ⟨1, 1, le_rfl⟩

private def layers : LayerData (incidence branches kind) where
  bounds := bounds
  atomLayer _ := bounds.bottom
  startLayer _ := bounds.bottom
  finishLayer line := if line = rootLine branches kind then .rootSentinel else .physical bounds.bottom

private def links : InitialLinkData (incidence branches kind) where
  linkEnds link := link.val.elim0

/-- The literal graft with the paper's first physical layer and no links. -/
def data : MoleculeData where
  incidence := incidence branches kind
  layers := layers branches kind
  links := links branches kind

/-- Every original Definition 3.1 well-formedness field of the graft is
proved from the two original branches, including complete paths and acyclicity. -/
theorem wellFormed : (data branches kind).WellFormed where
  linePathWellFormed := linePath branches kind
  atomsHaveTwoTopPorts := atomsHaveTwoTopPorts branches kind
  atomsHaveTwoBottomPorts := atomsHaveTwoBottomPorts branches kind
  parentAcyclic := parentAcyclic branches kind
  layerWellFormed :=
    { parentLayersMonotone := by intro parent child related; exact le_rfl
      atomsWithinLifespans := by
        intro atom line onLine
        refine ⟨le_rfl, ?_⟩
        change (if line = rootLine branches kind then FinishLayer.rootSentinel else .physical bounds.bottom).Contains bounds.bottom
        split_ifs
        · exact True.intro
        · exact le_rfl }
  initialLinkWellFormed :=
    { linkEnds_injective := by intro first second equal; exact first.val.elim0
      ellLo_eq_one := by intro link; rfl
      endpoints_start_at_one := by intro link; exact link.val.elim0 }

private def labels : LineLabeling (incidence branches kind) ℕ where
  toEmbedding :=
    { toFun := fun line => if line = rootLine branches kind then 1 else line.val.val + 2
      inj' := by
        intro first second equal
        by_cases firstRoot : first = rootLine branches kind
        · by_cases secondRoot : second = rootLine branches kind
          · exact firstRoot.trans secondRoot.symm
          · simp only [firstRoot, secondRoot, ite_true, ite_false] at equal
            omega
        · by_cases secondRoot : second = rootLine branches kind
          · simp only [firstRoot, secondRoot, ite_true, ite_false] at equal
            omega
          · simp only [firstRoot, secondRoot, ite_false] at equal
            apply Identity.equivFin.injective
            apply Fin.ext
            exact Nat.add_right_cancel equal }

/-- The complete original labeled molecule obtained by grafting the two
actual original branches under the chosen C/O root. -/
def molecule : LabeledMolecule where
  data := data branches kind
  wellFormed := wellFormed branches kind
  labels := labels branches kind

/-- Only the first incoming particle has the root sentinel. -/
theorem isRoot_iff (line : (molecule branches kind).data.incidence.Line) :
    (molecule branches kind).data.layers.IsRootLine line ↔ line = rootLine branches kind := by
  change (if line = rootLine branches kind then FinishLayer.rootSentinel else .physical bounds.bottom) = .rootSentinel ↔ _
  by_cases root : line = rootLine branches kind
  · simp [root]
  · simp [root]

/-- The graft has exactly the paper's unique root with label one. -/
theorem uniqueRoot : MoleculeData.HasUniqueRootLabeledOne (molecule branches kind) := by
  refine ⟨⟨rootLine branches kind, (isRoot_iff branches kind _).mpr rfl, ?_⟩, ?_⟩
  · intro line root
    exact (isRoot_iff branches kind line).mp root
  · intro line root
    have equal := (isRoot_iff branches kind line).mp root
    change (if line = rootLine branches kind then 1 else line.val.val + 2) = 1
    exact ite_eq_left equal

/-- The original intrinsic root-line choice recovers the constructed line. -/
theorem intrinsicRootLine : (molecule branches kind).section14RootLine (uniqueRoot branches kind) = rootLine branches kind :=
  (isRoot_iff branches kind _).mp ((molecule branches kind).section14RootLine_isRoot (uniqueRoot branches kind))

/-- The only fixed edge is exactly the certified top end of the root line. -/
theorem fixedRootEnd (edge : (molecule branches kind).data.incidence.Edge) :
    (molecule branches kind).data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
      edge = ((molecule branches kind).wellFormed.lineEndWellFormed.topEndOf (rootLine branches kind)).val := by
  change (incidence branches kind).edgeForm edge = .nonemptyEnd .fixed ↔
    edge = ((lineEnds branches kind).topEndOf (rootLine branches kind)).val
  have top : ((lineEnds branches kind).topEndOf (rootLine branches kind)).val = newTopEdge branches kind 0 :=
    topEnd_root_read branches kind 0
  rw [top]
  exact fixedEnd_iff branches kind edge

end
end Boltzmann.Molecule.Section14Graft
