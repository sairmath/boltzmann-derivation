module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixLineChronology
public import Boltzmann.Molecule.AllLineAtomPrefixRawIncidence
public import Mathlib.Data.List.NodupEquivFin

/-!
# Actual strict-word gaps and original all-line prefix edges

Locked source: arXiv:2408.07818v3, Definition 3.1(1)--(2), (5),
Definitions 3.7--3.8 and Definition 3.17 with its complete Footnote 6
and final all-O-deletion paragraph, printed pages 25--30.

The map below uses genuine ORIGINAL line-prefix traversals whose atom
lists are exactly the decoded chronological touch lists. The k-th actual
word gap maps to the k-th edge of that SAME genuine traversal, not to an
arbitrary member of an equinumerous edge fiber. For an untouched physical
line, its single gap maps to the all-line prefix's synthetic empty edge,
NOT to an original boundary edge. Original edge owners are retained.

No edge-form or fixed/free-end identification, initial-link erasure,
RawIncidenceIso, uncapped layer equality or semantic oracle acceptance
is asserted. The original raw prefix retains its original link carrier;
the word has no links. No source fullness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open Classical
open scoped NNReal

noncomputable section

private def retainedListFiberEquiv (data : MoleculeData)
    (selected : AtomSubmolecule data) (labels : NormalizedLineLabeling data.incidence)
    (particle : Fin data.incidence.lineCount) (edges : List data.incidence.Edge)
    (nodup : edges.Nodup)
    (fiber : ∀ edge, edge ∈ edges ↔
      data.incidence.lineOfEdge edge = labels.symm particle ∧
        EdgeMeetsAtomSubmolecule data selected edge)
    (intersects : data.incidence.LineIntersectsAtomSet selected (labels.symm particle)) :
    Fin edges.length ≃
      {edge : data.AllLineAtomPrefixEdge selected //
        labels (data.allLineAtomPrefixEdgeLine selected edge) = particle} :=
  (List.Nodup.getEquiv edges nodup).trans
    (Equiv.ofBijective (fun edge : {edge : data.incidence.Edge // edge ∈ edges} =>
      (⟨Sum.inl ⟨edge.1, ((fiber edge.1).mp edge.2).2⟩, by
        change labels (data.incidence.lineOfEdge edge.1) = particle
        rw [((fiber edge.1).mp edge.2).1, Equiv.apply_symm_apply]⟩ :
        {edge : data.AllLineAtomPrefixEdge selected //
          labels (data.allLineAtomPrefixEdgeLine selected edge) = particle})) (by
      constructor
      · intro first second equal
        apply Subtype.ext
        have same :
            (⟨first.1, ((fiber first.1).mp first.2).2⟩ : RetainedSubmoleculeEdge data selected) =
              ⟨second.1, ((fiber second.1).mp second.2).2⟩ :=
          Sum.inl.inj (congrArg Subtype.val equal)
        exact congrArg (fun edge : RetainedSubmoleculeEdge data selected => edge.1) same
      · rintro ⟨edge, owner⟩
        cases edge with
        | inl retained =>
            have line : data.incidence.lineOfEdge retained.1 = labels.symm particle := by
              apply labels.injective
              simpa only [allLineAtomPrefixEdgeLine, Equiv.apply_symm_apply] using owner
            exact ⟨⟨retained.1, (fiber retained.1).mpr ⟨line, retained.2⟩⟩, rfl⟩
        | inr empty =>
            have line : empty.1 = labels.symm particle := by
              apply labels.injective
              simpa only [allLineAtomPrefixEdgeLine, Equiv.apply_symm_apply] using owner
            exact False.elim (empty.2 (line.symm ▸ intersects))))

private theorem retainedListFiberEquiv_apply (data : MoleculeData)
    (selected : AtomSubmolecule data) (labels : NormalizedLineLabeling data.incidence)
    (particle : Fin data.incidence.lineCount) (edges : List data.incidence.Edge)
    (nodup : edges.Nodup)
    (fiber : ∀ edge, edge ∈ edges ↔
      data.incidence.lineOfEdge edge = labels.symm particle ∧
        EdgeMeetsAtomSubmolecule data selected edge)
    (intersects : data.incidence.LineIntersectsAtomSet selected (labels.symm particle))
    (index : Fin edges.length) :
    (retainedListFiberEquiv data selected labels particle edges nodup fiber intersects index).1 =
      Sum.inl ⟨edges.get index, ((fiber _).mp (List.get_mem edges index)).2⟩ := rfl

private def emptyLineFiberEquiv (data : MoleculeData)
    (selected : AtomSubmolecule data) (labels : NormalizedLineLabeling data.incidence)
    (particle : Fin data.incidence.lineCount)
    (noAtoms : ¬ data.incidence.LineIntersectsAtomSet selected (labels.symm particle)) :
    Fin 1 ≃ {edge : data.AllLineAtomPrefixEdge selected //
      labels (data.allLineAtomPrefixEdgeLine selected edge) = particle} where
  toFun _ := ⟨Sum.inr ⟨labels.symm particle, noAtoms⟩, labels.apply_symm_apply particle⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv edge := by
    apply Subtype.ext
    rcases edge with ⟨edge, owner⟩
    cases edge with
    | inl retained =>
        obtain ⟨port, portEdge, selectedAtom⟩ := retained.2
        apply False.elim
        apply noAtoms
        refine ⟨data.incidence.portAtom port, selectedAtom, port, rfl, ?_⟩
        apply labels.injective
        change labels (data.incidence.lineOfEdge (data.incidence.portEdge port)) = _
        rw [portEdge, Equiv.apply_symm_apply]
        exact owner
    | inr empty =>
        apply congrArg Sum.inr
        apply Subtype.ext
        apply labels.injective
        simpa only [allLineAtomPrefixEdgeLine, Equiv.apply_symm_apply] using owner.symm

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word
local notation "AtomEquiv" => definition73OriginalTargetPrefixAtomEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom < (query : ℝ))

private def originalPrefixData (particle : Fin target.incidence.lineCount)
    (intersects : target.incidence.LineIntersectsAtomSet Selected (labels.symm particle)) :
    Σ start : target.incidence.Atom, Σ upper : target.incidence.Edge,
      {initial : target.incidence.LineTraversal
        (hWF.linePathWellFormed.lineEnds.bottomEndOf (labels.symm particle)).1 start upper //
        initial.edges.Nodup ∧
          (∀ edge : target.incidence.Edge, edge ∈ initial.edges ↔
            target.incidence.lineOfEdge edge = labels.symm particle ∧
              EdgeMeetsAtomSubmolecule target Selected edge) ∧
          initial.atoms = List.ofFn
            (fun index : Fin (physicalCollisionWordTouchCount Word particle) =>
              ((AtomEquiv) (physicalCollisionWordTouchAtom Word particle index)).1)} :=
  Classical.choice (by
    obtain ⟨start, upper, initial, edgesNodup, _, _, _, edgeFiber, atomList⟩ :=
      exists_definition73OriginalTargetPrefixLineChronology hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query
          (labels.symm particle) intersects
    exact ⟨⟨start, upper, initial, edgesNodup, edgeFiber,
      atomList.trans (congrArg (fun p : Fin target.incidence.lineCount =>
        List.ofFn (fun i : Fin (physicalCollisionWordTouchCount Word p) =>
          ((AtomEquiv) (physicalCollisionWordTouchAtom Word p i)).1))
        (labels.apply_symm_apply particle))⟩⟩)

private theorem originalPrefixData_length (particle : Fin target.incidence.lineCount)
    (intersects : target.incidence.LineIntersectsAtomSet Selected (labels.symm particle)) :
    (originalPrefixData hWF hC firstLayer labels presentations tau hepsilon state hregular
      hD hinjective query particle intersects).2.2.1.edges.length =
        physicalCollisionWordTouchCount Word particle + 1 := by
  let originalPrefix := originalPrefixData hWF hC firstLayer labels presentations tau hepsilon
    state hregular hD hinjective query particle intersects
  change originalPrefix.2.2.1.edges.length = _
  rw [originalPrefix.2.2.1.length_edges_eq_length_atoms_add_one, originalPrefix.2.2.2.2.2,
    List.length_ofFn]

include hC firstLayer in
private theorem touchCount_eq_zero_of_no_original_atoms
    (particle : Fin target.incidence.lineCount)
    (noAtoms : ¬ target.incidence.LineIntersectsAtomSet Selected (labels.symm particle)) :
    physicalCollisionWordTouchCount Word particle = 0 := by
  by_contra nonzero
  let index : Fin (physicalCollisionWordTouchCount Word particle) :=
    ⟨0, Nat.pos_of_ne_zero nonzero⟩
  let atom := ((AtomEquiv) (physicalCollisionWordTouchAtom Word particle index)).1
  have beforeOnLine : state.2 atom < (query : ℝ) ∧
      target.incidence.AtomOnLine atom (labels.symm particle) := by
    apply (definition73OriginalTargetPrefixTouchAtoms_mem_iff hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query
        (labels.symm particle) atom).mp
    rw [congrArg (fun p : Fin target.incidence.lineCount =>
      List.ofFn (fun i : Fin (physicalCollisionWordTouchCount Word p) =>
        ((AtomEquiv) (physicalCollisionWordTouchAtom Word p i)).1))
      (labels.apply_symm_apply particle)]
    exact (List.mem_ofFn' _ _).mpr ⟨index, rfl⟩
  apply noAtoms
  refine ⟨atom, ?_, beforeOnLine.2⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact beforeOnLine.1

private def originalLineGapEquiv (particle : Fin target.incidence.lineCount) :
    Fin (physicalCollisionWordTouchCount Word particle + 1) ≃
      {edge : target.AllLineAtomPrefixEdge Selected //
        labels (target.allLineAtomPrefixEdgeLine Selected edge) = particle} :=
  if intersects : target.incidence.LineIntersectsAtomSet Selected (labels.symm particle) then
    let originalPrefix := originalPrefixData hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query particle intersects
    (finCongr (originalPrefixData_length hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query particle intersects).symm).trans
      (retainedListFiberEquiv target Selected labels particle originalPrefix.2.2.1.edges
        originalPrefix.2.2.2.1 originalPrefix.2.2.2.2.1 intersects)
  else
    (finCongr (show physicalCollisionWordTouchCount Word particle + 1 = 1 by
      rw [touchCount_eq_zero_of_no_original_atoms hWF hC firstLayer labels presentations tau
        hepsilon state hregular hD hinjective query particle intersects])).trans
      (emptyLineFiberEquiv target Selected labels particle intersects)

/-- The COMPLETE actual word edge carrier is equivalent to the original
all-line prefix edge carrier. Touched-line gaps use the genuine ordered
original edge list; untouched-line gaps use only the synthetic empty edge. -/
def definition73OriginalTargetPrefixEdgeEquiv :
    (WordRaw).Edge ≃ target.AllLineAtomPrefixEdge Selected :=
  (physicalCollisionWordEdgeEquivIdentity Word).symm.trans
    ((Equiv.sigmaCongrRight (fun particle => originalLineGapEquiv hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query particle)).trans
        (Equiv.sigmaFiberEquiv (fun edge : target.AllLineAtomPrefixEdge Selected =>
          labels (target.allLineAtomPrefixEdgeLine Selected edge))))

private theorem originalGapDecode (particle : Fin target.incidence.lineCount)
    (gap : Fin (physicalCollisionWordTouchCount Word particle + 1)) :
    (definition73OriginalTargetPrefixEdgeEquiv hWF hC firstLayer labels presentations tau
      hepsilon state hregular hD hinjective query)
        (physicalCollisionWordGapEdge Word particle gap) =
      ((originalLineGapEquiv hWF hC firstLayer labels presentations tau hepsilon state hregular
        hD hinjective query particle) gap).1 := by
  change (fun entry : PhysicalCollisionWordEdge Word =>
    ((originalLineGapEquiv hWF hC firstLayer labels presentations tau hepsilon state hregular
      hD hinjective query entry.1) entry.2).1)
      ((physicalCollisionWordEdgeEquivIdentity Word).symm
        (physicalCollisionWordEdgeEquivIdentity Word ⟨particle, gap⟩)) = _
  rw [Equiv.symm_apply_apply]

/-- The actual edge decoder retains the literal original physical owner,
including every synthetic edge on an untouched original particle line. -/
theorem definition73OriginalTargetPrefixEdgeEquiv_physicalOwner
    (edge : (WordRaw).Edge) :
    labels (target.allLineAtomPrefixEdgeLine Selected
      ((definition73OriginalTargetPrefixEdgeEquiv hWF hC firstLayer labels presentations tau
        hepsilon state hregular hD hinjective query) edge)) =
      (physicalCollisionWordLineEquivIdentity Word).symm ((WordRaw).lineOfEdge edge) := by
  obtain ⟨⟨particle, gap⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity Word).surjective edge
  calc
    _ = labels (target.allLineAtomPrefixEdgeLine Selected
        ((originalLineGapEquiv hWF hC firstLayer labels presentations tau hepsilon state
          hregular hD hinjective query particle) gap).1) :=
      congrArg (fun edge : target.AllLineAtomPrefixEdge Selected =>
        labels (target.allLineAtomPrefixEdgeLine Selected edge))
          (originalGapDecode hWF hC firstLayer labels presentations tau hepsilon state hregular
            hD hinjective query particle gap)
    _ = particle := ((originalLineGapEquiv hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query particle) gap).2
    _ = _ := ((congrArg (physicalCollisionWordLineEquivIdentity Word).symm
      (physicalCollisionWordRawIncidence_lineOfEdge_naming Word ⟨particle, gap⟩)).trans
        ((physicalCollisionWordLineEquivIdentity Word).symm_apply_apply particle)).symm

/-- A particle with no retained original atom maps to the SAME original
line's synthetic empty edge, never to a selected original bottom edge. -/
theorem definition73OriginalTargetPrefixEdgeEquiv_untouched
    (particle : Fin target.incidence.lineCount)
    (noAtoms : ¬ target.incidence.LineIntersectsAtomSet Selected (labels.symm particle))
    (gap : Fin (physicalCollisionWordTouchCount Word particle + 1)) :
    (definition73OriginalTargetPrefixEdgeEquiv hWF hC firstLayer labels presentations tau
      hepsilon state hregular hD hinjective query)
        (physicalCollisionWordGapEdge Word particle gap) =
      Sum.inr ⟨labels.symm particle, noAtoms⟩ := by
  rw [originalGapDecode hWF hC firstLayer labels presentations tau hepsilon state hregular
    hD hinjective query particle gap]
  simp only [originalLineGapEquiv, dite_eq_right noAtoms, Equiv.trans_apply, emptyLineFiberEquiv]
  rfl

/-- On each touched line the SAME map is literal indexing of ONE genuine
original prefix traversal: its atoms are the decoded chronological touch
list, its edges are exactly the retained original edge fiber, and gap k
is precisely edge k. The only index cast is the proved list-length equality. -/
theorem definition73OriginalTargetPrefixEdgeEquiv_chronologicalGaps
    (particle : Fin target.incidence.lineCount)
    (intersects : target.incidence.LineIntersectsAtomSet Selected (labels.symm particle)) :
    ∃ (start : target.incidence.Atom) (upper : target.incidence.Edge)
        (initial : target.incidence.LineTraversal
          (hWF.linePathWellFormed.lineEnds.bottomEndOf (labels.symm particle)).1 start upper),
      initial.edges.Nodup ∧
        (∀ edge : target.incidence.Edge, edge ∈ initial.edges ↔
          target.incidence.lineOfEdge edge = labels.symm particle ∧
            EdgeMeetsAtomSubmolecule target Selected edge) ∧
        initial.atoms = List.ofFn
          (fun index : Fin (physicalCollisionWordTouchCount Word particle) =>
            ((AtomEquiv) (physicalCollisionWordTouchAtom Word particle index)).1) ∧
        ∃ lengthEq : initial.edges.length = physicalCollisionWordTouchCount Word particle + 1,
          ∀ gap : Fin (physicalCollisionWordTouchCount Word particle + 1),
            ∃ retained : EdgeMeetsAtomSubmolecule target Selected
                (initial.edges.get (Fin.cast lengthEq.symm gap)),
              (definition73OriginalTargetPrefixEdgeEquiv hWF hC firstLayer labels presentations
                tau hepsilon state hregular hD hinjective query)
                  (physicalCollisionWordGapEdge Word particle gap) =
                Sum.inl ⟨initial.edges.get (Fin.cast lengthEq.symm gap), retained⟩ := by
  let originalPrefix := originalPrefixData hWF hC firstLayer labels presentations tau hepsilon state
    hregular hD hinjective query particle intersects
  let lengthEq := originalPrefixData_length hWF hC firstLayer labels presentations tau hepsilon
    state hregular hD hinjective query particle intersects
  refine ⟨originalPrefix.1, originalPrefix.2.1, originalPrefix.2.2.1, originalPrefix.2.2.2.1,
    originalPrefix.2.2.2.2.1, originalPrefix.2.2.2.2.2, lengthEq, ?_⟩
  intro gap
  let index : Fin originalPrefix.2.2.1.edges.length := Fin.cast lengthEq.symm gap
  refine ⟨((originalPrefix.2.2.2.2.1 _).mp (List.get_mem originalPrefix.2.2.1.edges index)).2, ?_⟩
  rw [originalGapDecode hWF hC firstLayer labels presentations tau hepsilon state hregular
    hD hinjective query particle gap]
  simp only [originalLineGapEquiv, dite_eq_left intersects, Equiv.trans_apply]
  exact retainedListFiberEquiv_apply target Selected labels particle originalPrefix.2.2.1.edges
    originalPrefix.2.2.2.1 originalPrefix.2.2.2.2.1 intersects index

end

end Boltzmann.Molecule.MoleculeData.WellFormed
