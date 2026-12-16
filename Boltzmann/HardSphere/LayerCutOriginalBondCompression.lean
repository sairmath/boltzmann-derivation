module

public import Boltzmann.HardSphere.LayerCutOccurrenceFibers
public import Boltzmann.HardSphere.LayerCutEmptyOccurrences
public import Boltzmann.Molecule.LayerBearingLineTraversals
public import Boltzmann.HardSphere.Equation588GlobalEmptyRunPartition

/-!
# Original cross-layer bonds induce actual maximal compression runs

An actual original bond is located in a complete original line traversal.
Its two true endpoint atoms are consecutive in that traversal, by the
stored step constructor and the original per-side bond uniqueness. The
literal monotone atom list therefore has no atom at a strictly intermediate
physical layer. Full owner-occurrence recovery then constructs the actual
compression run, including every intermediate occurrence.

Source: Definition 3.1(2),(5c), pages 25--27; Definition 3.18, pages
31--32; and the same-line merge preceding (5.88), pages 57--58. Neither a
gap, a target edge, nor an original-to-candidate edge equivalence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem traversal_bond_atom_split {raw : RawIncidence}
    (orientation : raw.BondOrientationWellFormed)
    {incoming top : raw.Edge} {start : raw.Atom}
    (walk : raw.LineTraversal incoming start top)
    {edge : raw.Edge} {parent child : raw.Atom}
    (via : raw.ParentVia edge parent child)
    (member : edge ∈ walk.edges) (notIncoming : edge ≠ incoming) (notTop : edge ≠ top) :
    ∃ before after : List raw.Atom, walk.atoms = before ++ child :: parent :: after := by
  induction walk with
  | finish serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false]
        at member
      exact False.elim (member.elim notIncoming notTop)
  | @step incoming bond top current next serial stepVia rest ih =>
      have inRest : edge ∈ rest.edges :=
        (List.mem_cons.mp member).resolve_left notIncoming
      by_cases sameBond : edge = bond
      · subst edge
        have parentSame : parent = next :=
          (orientation.eq_parentAtom_of_parentVia via).trans
            (orientation.eq_parentAtom_of_parentVia stepVia).symm
        have childSame : child = current :=
          (orientation.eq_childAtom_of_parentVia via).trans
            (orientation.eq_childAtom_of_parentVia stepVia).symm
        subst parent
        subst child
        obtain ⟨after, tail⟩ := rest.exists_atoms_tail
        exact ⟨[], after, by simp only [RawIncidence.LineTraversal.atoms, tail, List.nil_append]⟩
      · obtain ⟨before, after, split⟩ := ih inRest sameBond notTop
        exact ⟨current :: before, after, by
          simp only [RawIncidence.LineTraversal.atoms, split, List.cons_append]⟩

namespace MoleculeData

/-- Every original atom on the owner of an actual parent bond is outside
the strict interval between that bond's actual endpoint atom layers. -/
theorem originalBond_noIntermediateAtomLayer (data : MoleculeData)
    (h : data.WellFormed) {edge : data.incidence.Edge}
    {parent child : data.incidence.Atom} (via : data.incidence.ParentVia edge parent child)
    (atom : data.incidence.Atom)
    (onLine : data.incidence.AtomOnLine atom (data.incidence.lineOfEdge edge)) :
    ¬ ((data.layers.atomLayer child).1 < (data.layers.atomLayer atom).1 ∧
      (data.layers.atomLayer atom).1 < (data.layers.atomLayer parent).1) := by
  have childOnLine := (data.incidence.parentVia_atomsOnLine via).2
  obtain ⟨start, whole, _, _, wholeEdges, _⟩ := data.exists_traversal_of_layer_intersects h
    (data.layers.atomLayer child) (data.incidence.lineOfEdge edge)
    ⟨child, (data.layers.mem_atomsAt _ child).mpr rfl, childOnLine⟩
  have inWhole : edge ∈ whole.edges := List.mem_toFinset.mp (by
    rw [wholeEdges, data.incidence.mem_edgesOfLine])
  have notBottom : edge ≠ (h.lineEndWellFormed.bottomEndOf (data.incidence.lineOfEdge edge)).1 := by
    intro same
    have endForm := (data.incidence.mem_endEdges edge).mp
      ((data.incidence.mem_bottomEndEdges _).mp
        (same.symm ▸ (h.lineEndWellFormed.bottomEndOf (data.incidence.lineOfEdge edge)).2)).1
    simp [via.1] at endForm
  have notTop : edge ≠ (h.lineEndWellFormed.topEndOf (data.incidence.lineOfEdge edge)).1 := by
    intro same
    have endForm := (data.incidence.mem_endEdges edge).mp
      ((data.incidence.mem_topEndEdges _).mp
        (same.symm ▸ (h.lineEndWellFormed.topEndOf (data.incidence.lineOfEdge edge)).2)).1
    simp [via.1] at endForm
  obtain ⟨before, after, split⟩ := traversal_bond_atom_split h.bondOrientation
    whole via inWhole notBottom notTop
  have ordered := whole.atoms_layerPairwise data.layers h.parentLayersMonotone
  rw [split, List.pairwise_append] at ordered
  have member : atom ∈ before ++ child :: parent :: after := by
    rw [← split]
    exact List.mem_toFinset.mp
      (data.incidence.atomsOnLine_subset_traversal_atoms h.linePathWellFormed
        (data.incidence.lineOfEdge edge) whole wholeEdges
        ((data.incidence.mem_atomsOnLine _ atom).mpr onLine))
  intro inside
  rcases List.mem_append.mp member with inBefore | inTail
  · have leChild := ordered.2.2 atom inBefore child (by simp)
    exact (Nat.not_lt_of_ge leChild) inside.1
  · rcases List.mem_cons.mp inTail with rfl | inTail
    · exact (Nat.lt_irrefl _) inside.1
    · rcases List.mem_cons.mp inTail with rfl | inAfter
      · exact (Nat.lt_irrefl _) inside.2
      · have leAtom := (List.pairwise_cons.mp
          (List.pairwise_cons.mp ordered.2.1).2).1 atom inAfter
        exact (Nat.not_lt_of_ge leAtom) inside.2

end MoleculeData
end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- Every original bond with two distinct increasing physical endpoint
layers gives a unique actual compression run at those exact layer indices.
All intermediate emptiness is proved from the original complete path. -/
theorem layerCutOriginalBond_existsUnique_compression
    (edge : M.data.incidence.Edge) (parent child : M.data.incidence.Atom)
    (via : M.data.incidence.ParentVia edge parent child)
    (ordered : (M.data.layers.atomLayer child).1 < (M.data.layers.atomLayer parent).1) :
    ∃! run : Equation588MaximalEmptyRunCompression
        (layerCutExactRegularSequence parameters ell M representative)
        ((layerCutPushoutLineEquivOriginalLine parameters ell M representative).symm
          (M.data.incidence.lineOfEdge edge)),
      run.lower.1.1.1 = (M.data.layers.atomLayer child).1 ∧
        run.upper.1.1.1 = (M.data.layers.atomLayer parent).1 := by
  let owner := (layerCutPushoutLineEquivOriginalLine parameters ell M representative).symm
    (M.data.incidence.lineOfEdge edge)
  let occurrence (atom : M.data.incidence.Atom)
      (onLine : M.data.incidence.AtomOnLine atom (M.data.incidence.lineOfEdge edge)) :
      {occurrence : M.data.LayerOccurrence // occurrence.2.1 =
        layerCutPushoutLineEquivOriginalLine parameters ell M representative owner} :=
    ⟨⟨M.data.layers.atomLayer atom, M.data.exactLayerLineOfAtomOnLine M.wellFormed
      (M.data.layers.atomLayer atom) atom rfl (M.data.incidence.lineOfEdge edge) onLine⟩,
      (layerCutPushoutLineEquivOriginalLine parameters ell M representative).apply_symm_apply _ |>.symm⟩
  let recover := layerCutOwnerOccurrenceEquiv parameters ell M representative owner
  let lower := recover.symm (occurrence child (M.data.incidence.parentVia_atomsOnLine via).2)
  let upper := recover.symm (occurrence parent (M.data.incidence.parentVia_atomsOnLine via).1)
  have layerIndex (atom : M.data.incidence.Atom)
      (onLine : M.data.incidence.AtomOnLine atom (M.data.incidence.lineOfEdge edge)) :
      (recover.symm (occurrence atom onLine)).1.1.1 = (M.data.layers.atomLayer atom).1 :=
    layerCutOwnerOccurrenceEquiv_symm_layer parameters ell M representative owner _
  have notEmpty (atom : M.data.incidence.Atom)
      (onLine : M.data.incidence.AtomOnLine atom (M.data.incidence.lineOfEdge edge)) :
      ¬ Equation588PushoutLineOccurrenceIsEmpty (recover.symm (occurrence atom onLine)) := by
    apply (layerCutOccurrence_not_empty_iff parameters ell M representative _).mpr
    have decoded := congrArg Subtype.val (recover.apply_symm_apply (occurrence atom onLine))
    change layerCutTaggedLineEquivOccurrence parameters ell M representative
      (recover.symm (occurrence atom onLine)).1 = (occurrence atom onLine).1 at decoded
    rw [decoded]
    exact ⟨atom, (M.data.layers.mem_atomsAt _ atom).mpr rfl, onLine⟩
  let run : Equation588MaximalEmptyRunCompression
      (layerCutExactRegularSequence parameters ell M representative) owner := {
    lower := lower
    upper := upper
    lower_lt_upper := by simpa only [lower, upper, layerIndex] using ordered
    lower_nonempty := notEmpty _ _
    upper_nonempty := notEmpty _ _
    interior_empty := by
      intro middle lowerLt upperLt
      apply (layerCutOccurrence_empty_iff parameters ell M representative middle).mpr
      rintro ⟨atom, layerMem, onLine⟩
      have ownerEq := layerCutOwnerOccurrenceEquiv_rawLine
        parameters ell M representative owner middle
      have layerEq := (M.data.layers.mem_atomsAt _ atom).mp layerMem
      have ownerValue : layerCutPushoutLineEquivOriginalLine parameters ell M representative owner =
          M.data.incidence.lineOfEdge edge :=
        (layerCutPushoutLineEquivOriginalLine parameters ell M representative).apply_symm_apply _
      rw [ownerEq, ownerValue] at onLine
      apply M.data.originalBond_noIntermediateAtomLayer M.wellFormed via atom onLine
      constructor
      · rw [layerEq]
        simpa only [lower, layerIndex, layerCutTaggedLineEquivOccurrence_layer] using lowerLt
      · rw [layerEq]
        simpa only [upper, layerIndex, layerCutTaggedLineEquivOccurrence_layer] using upperLt }
  refine ⟨run, ⟨layerIndex _ _, layerIndex _ _⟩, ?_⟩
  intro other sameLayers
  apply equation588MaximalEmptyRunCompression_ext
  · apply equation588PushoutLineOccurrencePiece_injective
    exact Subtype.ext (sameLayers.1.trans (layerIndex _ _).symm)
  · apply equation588PushoutLineOccurrencePiece_injective
    exact Subtype.ext (sameLayers.2.trans (layerIndex _ _).symm)

end
end Boltzmann.HardSphere
