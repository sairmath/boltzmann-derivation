module

public import Boltzmann.Molecule.Section14DescendantTreeClass

/-! # Proposition 14.4: incidence reconstruction gives the original equivalence

For the actual first-layer family, the fixed top end determines the root
line. The only physical layer is one and the only root sentinel is on that
line. Thus an exact incidence isomorphism extends to all original layer,
link and root-label data. No weaker replacement quotient is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)

private theorem physical_layer_one {k : ℕ} {P : LabeledMolecule}
    (tree : Section14DescendantTree k P) (layer : AtomLayer P.data.layers.bounds) : layer.1 = 1 := by
  have lower := layer.lower_le
  have upper := layer.le_upper
  have lo := tree.lowerLayer
  have hi := tree.upperLayer
  omega

private theorem isRoot_iff {k : ℕ} {P : LabeledMolecule}
    (tree : Section14DescendantTree k P) (line : P.data.incidence.Line) :
    P.data.layers.IsRootLine line ↔ line = P.section14RootLine tree.uniqueRoot := by
  constructor
  · exact (Classical.choose_spec tree.uniqueRoot.1).2 line
  · intro same
    rw [same]
    exact P.section14RootLine_isRoot tree.uniqueRoot

private theorem finish_code {k : ℕ} {P : LabeledMolecule}
    (tree : Section14DescendantTree k P) (line : P.data.incidence.Line) :
    FinishLayer.exactCode (P.data.layers.finishLayer line) =
      if line = P.section14RootLine tree.uniqueRoot then none else some 1 := by
  by_cases root : line = P.section14RootLine tree.uniqueRoot
  · rw [ite_eq_left root, (isRoot_iff tree line).mpr root]
    rfl
  · rw [ite_eq_right root]
    cases form : P.data.layers.finishLayer line with
    | rootSentinel => exact False.elim (root ((isRoot_iff tree line).mp form))
    | physical layer => exact congrArg some (physical_layer_one tree layer)

/-- Exact incidence preservation sends the actual fixed root particle to
the actual fixed root particle, with no separately supplied alignment. -/
theorem rawIso_rootLine (iso : RawIncidenceIso M.data.incidence N.data.incidence) :
    iso.lineEquiv (M.section14RootLine source.uniqueRoot) = N.section14RootLine target.uniqueRoot := by
  let edge := (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine source.uniqueRoot)).val
  have fixed : M.data.incidence.edgeForm edge = .nonemptyEnd .fixed := (source.fixedRootEnd edge).mpr rfl
  have mapped := (target.fixedRootEnd (iso.edgeEquiv edge)).mp ((iso.edgeForm_map edge).trans fixed)
  calc
    iso.lineEquiv (M.section14RootLine source.uniqueRoot) = iso.lineEquiv (M.data.incidence.lineOfEdge edge) :=
      congrArg iso.lineEquiv (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _).symm
    _ = N.data.incidence.lineOfEdge (iso.edgeEquiv edge) := (iso.lineOfEdge_map edge).symm
    _ = N.section14RootLine target.uniqueRoot := by
      rw [mapped]
      exact N.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _

include source target in
private theorem bounds_eq : M.data.layers.bounds = N.data.layers.bounds := by
  have extensionality (first second : LayerBounds)
      (lower : first.ellLo = second.ellLo) (upper : first.ellHi = second.ellHi) : first = second := by
    cases first
    cases second
    cases lower
    cases upper
    rfl
  exact extensionality _ _ (source.lowerLayer.trans target.lowerLayer.symm)
    (source.upperLayer.trans target.upperLayer.symm)

/-- Once the original incidence has been reconstructed, every remaining
field of Definition 3.3 follows for the actual paper tree family. -/
def extendRawIso (iso : RawIncidenceIso M.data.incidence N.data.incidence) : LabeledMoleculeIso M N where
  dataIso :=
    { incidenceIso := iso
      bounds_eq := bounds_eq source target
      atomLayer_map := fun atom => (physical_layer_one target _).trans (physical_layer_one source _).symm
      startLayer_map := fun line => (physical_layer_one target _).trans (physical_layer_one source _).symm
      finishLayer_map := fun line => by
        rw [finish_code target, finish_code source]
        rw [← rawIso_rootLine source target iso]
        simp only [iso.lineEquiv.injective.eq_iff]
      linkEnds_map := fun link => Fin.elim0 (Fin.cast source.noInitialLinks link.val) }
  rootLabel_map := fun line root => by
    have mappedRoot : N.data.layers.IsRootLine (iso.lineEquiv line) := by
      apply (isRoot_iff target _).mpr
      rw [(isRoot_iff source line).mp root]
      exact rawIso_rootLine source target iso
    exact (target.uniqueRoot.2 _ mappedRoot).trans (source.uniqueRoot.2 line root).symm

end
end Boltzmann.Molecule.Section14DescendantTree
