module

public import Boltzmann.HardSphere.Section5RestrictedActualContacts
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight
public import Boltzmann.HardSphere.Definition514LiteralOverlapOrderSplit
public import Boltzmann.HardSphere.Definition529ActualComponentClusterProduct

/-!
# Actual ordered contacts on the original marked components

Actual restricted joined-pair contacts and the existing literal O-order
partition identify the complete original ordered-contact event with the
conjunction of the actual residual/single events. Local clocks are assembled
through the existing full O-atom equivalence. This holds on every original
physical input, including absent-contact inputs and empty components, and
requires no legacy total dynamics realization or supplied factorization.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
  {N : ℕ} (deleted : AllODeletedCMolecule M.1.data)
  (bounds : ∀ line, M.1.labels line ∈ Finset.Icc 1 N)

private abbrev Part := Option (Definition514SingleRoot M Hprev)
private abbrev whole := definition514ExactFAtRootOneLayerMolecule M
private abbrev component (part : Part M Hprev) := definition514ActualComponentOneLayerMolecule M Hprev part

include bounds in
private theorem componentBounds (part : Part M Hprev)
    (line : (component M Hprev part).molecule.data.incidence.Line) :
    (component M Hprev part).molecule.labels line ∈ Finset.Icc 1 N := by
  cases part with
  | none =>
    exact restrictedActual_labelBounds (whole M)
      (definition514ActualComponentSet M Hprev none) bounds line
  | some root =>
    exact restrictedActual_labelBounds (whole M)
      (definition514ActualComponentSet M Hprev (some root)) bounds line

variable (localDeletion : ∀ part : Part M Hprev,
  AllODeletedCMolecule (component M Hprev part).molecule.data)

private abbrev originalBoundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (whole M) deleted bounds M.1.labels.injective
private abbrev componentBoundary (part : Part M Hprev) := definition57ExactCanonicalCarrierBoundary_of_labels
  (component M Hprev part) (localDeletion part) (componentBounds M Hprev bounds part)
  (component M Hprev part).molecule.labels.injective

private theorem componentIndex (part : Part M Hprev) : Definition57ExactPaperOAtomIndexing (component M Hprev part) :=
  definition57ExactPaperOAtomIndexing_of_forest (component M Hprev part)
    ((definition514ActualComponentRestriction M Hprev part).deletedClusterGraph_isForest_of_source
      M.2.1.2.2.2.2.2)

private theorem atomRead (part : Part M Hprev) (atom : Definition57LayerOAtom (component M Hprev part)) :
    definition57ExactLayerOAtomSelectedSource (source := whole M) (target := component M Hprev part)
      (definition514ActualComponentRestriction M Hprev part) atom =
      definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, atom⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  change ((definition514ActualComponentRestriction M Hprev part).atomEquiv.symm atom.1.1).1 =
    definition514ComponentAtomEmbedding M Hprev part atom.1.1
  exact definition514ActualComponentRestriction_atom_source M Hprev part atom.1.1

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : ℝ≥0) (index : Definition57ExactPaperOAtomIndexing (whole M))
  (initial : Definition51FullConfiguration d N)

private theorem contactRead (part : Part M Hprev)
    (atom : Definition57LayerOAtom (component M Hprev part)) (time : ℝ≥0) :
    let localB := componentBoundary M Hprev bounds localDeletion part
    let localPair := (componentIndex M Hprev part).joinedPair atom
    let originalB := originalBoundary M deleted bounds
    let originalPair := index.joinedPair (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, atom⟩)
    (∃ context : EdgeContext hd positive parameters.Lambda parameters.Gamma tau
        (joinedPairMolecules (component M Hprev part) localB localPair) initial,
      EdgeInteraction context (localB.joinedPair localPair).firstEdge (localB.joinedPair localPair).secondEdge ∧
        EdgePrecollisionAt context (localB.joinedPair localPair).firstEdge (localB.joinedPair localPair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive parameters.Lambda parameters.Gamma tau
        (joinedPairMolecules (whole M) originalB originalPair) initial,
      EdgeInteraction context (originalB.joinedPair originalPair).firstEdge (originalB.joinedPair originalPair).secondEdge ∧
        EdgePrecollisionAt context (originalB.joinedPair originalPair).firstEdge (originalB.joinedPair originalPair).secondEdge time) := by
  dsimp only
  have pairRead : definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
      (source := whole M) (target := component M Hprev part) (definition514ActualComponentRestriction M Hprev part)
      ((componentIndex M Hprev part).joinedPair atom) =
      index.joinedPair (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, atom⟩) := by
    rw [← atomRead M Hprev part atom]
    apply Subtype.ext
    exact definition57ExactOAtomClusterEdgePair_selectedSource
      (source := whole M) (target := component M Hprev part) (definition514ActualComponentRestriction M Hprev part) atom
  rw [← pairRead]
  cases part with
  | none =>
    exact restrictedActualJoinedPairTimedEvent_iff hd positive parameters.Lambda parameters.Gamma tau initial
      (whole M) (definition514ActualComponentSet M Hprev none) deleted (localDeletion none) bounds
      ((componentIndex M Hprev none).joinedPair atom) time
  | some root =>
    exact restrictedActualJoinedPairTimedEvent_iff hd positive parameters.Lambda parameters.Gamma tau initial
      (whole M) (definition514ActualComponentSet M Hprev (some root)) deleted (localDeletion (some root)) bounds
      ((componentIndex M Hprev (some root)).joinedPair atom) time

/-- Every complete original physical ordered-contact event is exactly the
conjunction of the independently constructed actual marked-component events.
The full literal O order and original times are retained in both directions. -/
theorem markedActualOrderedContactEvent_iff_components :
    paperOrderedContactEvent (whole M) (originalBoundary M deleted bounds) hd positive
      parameters.Lambda parameters.Gamma tau index initial ↔
      ∀ part : Part M Hprev,
        paperOrderedContactEvent (component M Hprev part) (componentBoundary M Hprev bounds localDeletion part)
          hd positive parameters.Lambda parameters.Gamma tau (componentIndex M Hprev part) initial := by
  let atoms := definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev
  constructor
  · rintro ⟨times, order⟩ part
    have contacts (atom : Definition57LayerOAtom (component M Hprev part)) :=
      (contactRead M Hprev deleted bounds localDeletion hd positive tau index initial part atom
        (times.overlapTime (atoms ⟨part, atom⟩))).mpr
        ⟨(times.interaction (atoms ⟨part, atom⟩)).context,
          (times.interaction (atoms ⟨part, atom⟩)).interaction, times.actualPrecollision (atoms ⟨part, atom⟩)⟩
    refine ⟨{
      interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
      overlapTime := fun atom => times.overlapTime (atoms ⟨part, atom⟩)
      actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }, ?_⟩
    exact (definition514LiteralOverlapOrderEvent_iff_componentEvents M Hprev times.overlapTime).mp order part
  · intro events
    choose times orders using events
    let clock := fun atom => (times (atoms.symm atom).1).overlapTime (atoms.symm atom).2
    have clockRead (part : Part M Hprev) (atom : Definition57LayerOAtom (component M Hprev part)) :
        clock (atoms ⟨part, atom⟩) = (times part).overlapTime atom := by
      exact congrArg (fun entry => (times entry.1).overlapTime entry.2) (atoms.symm_apply_apply ⟨part, atom⟩)
    have contacts (atom : Definition57LayerOAtom (whole M)) :
        ∃ context : EdgeContext hd positive parameters.Lambda parameters.Gamma tau
            (joinedPairMolecules (whole M) (originalBoundary M deleted bounds) (index.joinedPair atom)) initial,
          EdgeInteraction context ((originalBoundary M deleted bounds).joinedPair (index.joinedPair atom)).firstEdge
            ((originalBoundary M deleted bounds).joinedPair (index.joinedPair atom)).secondEdge ∧
          EdgePrecollisionAt context ((originalBoundary M deleted bounds).joinedPair (index.joinedPair atom)).firstEdge
            ((originalBoundary M deleted bounds).joinedPair (index.joinedPair atom)).secondEdge (clock atom) := by
      obtain ⟨⟨part, localAtom⟩, rfl⟩ := atoms.surjective atom
      rw [clockRead]
      exact (contactRead M Hprev deleted bounds localDeletion hd positive tau index initial part localAtom
        ((times part).overlapTime localAtom)).mp
        ⟨((times part).interaction localAtom).context, ((times part).interaction localAtom).interaction,
          (times part).actualPrecollision localAtom⟩
    refine ⟨{
      interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
      overlapTime := clock
      actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }, ?_⟩
    apply (definition514LiteralOverlapOrderEvent_iff_componentEvents M Hprev clock).mpr
    intro part
    have sameClock : (fun atom => clock (atoms ⟨part, atom⟩)) = (times part).overlapTime :=
      funext (clockRead part)
    change Definition57OverlapOrderEvent (component M Hprev part) (fun atom => clock (atoms ⟨part, atom⟩))
    rw [sameClock]
    exact orders part


private theorem bodyProduct :
    clusterSupportIndicator (whole M) (originalBoundary M deleted bounds) hd positive
      parameters.Lambda parameters.Gamma tau initial =
      ∏ part : Part M Hprev,
        clusterSupportIndicator (component M Hprev part) (componentBoundary M Hprev bounds localDeletion part)
          hd positive parameters.Lambda parameters.Gamma tau initial := by
  unfold clusterSupportIndicator
  let factor := fun cluster : Definition57ExactCluster M.1 =>
    if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau
      ((originalBoundary M deleted bounds).clusters.molecule cluster) initial then (1 : ℝ) else 0
  have reindex := (definition514ActualComponentClusterFamilyEquiv M Hprev).prod_comp factor
  rw [Fintype.prod_sigma] at reindex
  change (∏ cluster, factor cluster) = _
  rw [← reindex]
  apply Finset.prod_congr rfl
  intro part _
  apply Finset.prod_congr rfl
  intro cluster _
  have compare : actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau
      ((componentBoundary M Hprev bounds localDeletion part).clusters.molecule cluster) initial ↔
      actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau
        ((originalBoundary M deleted bounds).clusters.molecule
          (definition514ActualComponentClusterFamilyEquiv M Hprev ⟨part, cluster⟩)) initial := by
    cases part with
    | none =>
      exact restrictedActualClusterEvent_iff (whole M) (definition514ActualComponentSet M Hprev none)
        deleted (localDeletion none) cluster bounds hd positive parameters.Lambda parameters.Gamma tau initial
    | some root =>
      exact restrictedActualClusterEvent_iff (whole M) (definition514ActualComponentSet M Hprev (some root))
        deleted (localDeletion (some root)) cluster bounds hd positive parameters.Lambda parameters.Gamma tau initial
  exact congrArg (fun event : Prop => if event then (1 : ℝ) else 0) (propext compare).symm

/-- The actual full three-factor paper multiplier splits over the original
marked components on a physical-input conull set, with all BODY factors,
joined pairs and strict O order retained. No contact-existence hypothesis or
legacy total-dynamics realization is needed. This does not yet split the
additional signed Penrose AL-prime multiplier or the raw operator fibers. -/
theorem ae_markedActualPaperWeight_eq_componentProduct :
    ∀ᵐ point : Definition51FullConfiguration d N ∂volume,
      paperWeight (whole M) (originalBoundary M deleted bounds) hd positive
        parameters.Lambda parameters.Gamma tau point index =
        ∏ part : Part M Hprev,
          paperWeight (component M Hprev part) (componentBoundary M Hprev bounds localDeletion part)
            hd positive parameters.Lambda parameters.Gamma tau point (componentIndex M Hprev part) := by
  have localRead := ae_all_iff.mpr (fun part : Part M Hprev =>
    ae_paperWeight_eq_body_mul_orderedContact (component M Hprev part)
      (componentBoundary M Hprev bounds localDeletion part) hd positive parameters.Lambda parameters.Gamma tau
      (componentIndex M Hprev part))
  filter_upwards [ae_paperWeight_eq_body_mul_orderedContact (whole M) (originalBoundary M deleted bounds)
    hd positive parameters.Lambda parameters.Gamma tau index, localRead] with point wholeRead each
  have contacts : definition57PropositionIndicator
      (paperOrderedContactEvent (whole M) (originalBoundary M deleted bounds) hd positive
        parameters.Lambda parameters.Gamma tau index point) =
      ∏ part : Part M Hprev, definition57PropositionIndicator
        (paperOrderedContactEvent (component M Hprev part) (componentBoundary M Hprev bounds localDeletion part)
          hd positive parameters.Lambda parameters.Gamma tau (componentIndex M Hprev part) point) := by
    simp only [definition57PropositionIndicator]
    rw [definition55_finiteIndicatorProduct_eq_indicator_forall]
    rw [markedActualOrderedContactEvent_iff_components M Hprev deleted bounds localDeletion hd positive tau index point]
    split_ifs <;> rfl
  rw [wholeRead, bodyProduct M Hprev deleted bounds localDeletion hd positive tau point, contacts,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro part _
  exact (each part).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
