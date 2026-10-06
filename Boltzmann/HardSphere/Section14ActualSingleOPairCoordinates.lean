module

public import Boltzmann.HardSphere.Section14ActualSingleOOrbit
public import Boltzmann.HardSphere.Section14ActualOneAtomGeometry
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

/-!
# The original branch coordinates of the actual single-O orbit pair

The actual pair's physical labels come from its genuine joined-cluster
reconstructions. Their line and label readers, followed by the canonical
physical chart, read exactly two native line phases. The disjoint physical
particle sets make those lines distinct. The original one-atom F geometry
and the none-presentation data isomorphism then identify them with the two
branches of any supplied genuine original atom presentation, possibly in
the opposite order.

The strict incoming contact is unchanged by this proved branch exchange
at the same real time. This is the coordinate bridge from the actual I3
orbit row to its original fixed-top contact source; no measure, signed
integral or kernel equality is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleOPairCoordinates

open Classical Boltzmann.Molecule
open Section5ActualAE.Topological Section14ActualSingleOOrbit

noncomputable section

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev split := actualRealizedPairSplit two (presentation M two supported permutation).pair
private abbrev small := (presentation M two supported permutation).small
private abbrev marking := (presentation M two supported permutation).markedNone.previousLabels
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two
  (presentation M two supported permutation).pair
private abbrev nativeM := definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit (split M two supported permutation)).retainedOwnerMolecule
    (small M two supported permutation)) (marking M two supported permutation) none
private abbrev bounds := markedActualComponentBounds (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation)
  (roots M two supported permutation) none
private abbrev boundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (nativeM M two supported permutation)
  (markedActualDeletion (split M two supported permutation) (small M two supported permutation)
    (marking M two supported permutation) (roots M two supported permutation) none)
  (bounds M two supported permutation) (nativeM M two supported permutation).molecule.labels.injective
private abbrev indexing := definition57ExactPaperOAtomIndexing_of_forest
  (nativeM M two supported permutation)
  ((definition514ActualComponentRestriction
    ((canonicalSourceSplit (split M two supported permutation)).retainedOwnerMolecule
      (small M two supported permutation)) (marking M two supported permutation) none).deletedClusterGraph_isForest_of_source
        (((canonicalSourceSplit (split M two supported permutation)).retainedOwnerMolecule
          (small M two supported permutation)).2.1.2.2.2.2.2))
private abbrev joined (atom : M.1.data.incidence.OAtom) :=
  (boundary M two supported permutation).joinedPair
    ((indexing M two supported permutation).joinedPair
      (actualSingleOOrbitLayerOAtom M two supported permutation atom))
private abbrev molecules (atom : M.1.data.incidence.OAtom) :=
  Section5ActualAE.joinedPairMolecules (nativeM M two supported permutation)
    (boundary M two supported permutation)
    ((indexing M two supported permutation).joinedPair
      (actualSingleOOrbitLayerOAtom M two supported permutation atom))
private abbrev firstLocalLine (atom : M.1.data.incidence.OAtom) :=
  (molecules M two supported permutation atom).first.data.incidence.lineOfEdge
    (joined M two supported permutation atom).firstEdge
private abbrev secondLocalLine (atom : M.1.data.incidence.OAtom) :=
  (molecules M two supported permutation atom).second.data.incidence.lineOfEdge
    (joined M two supported permutation atom).secondEdge
private abbrev firstRealization (atom : M.1.data.incidence.OAtom) :=
  (boundary M two supported permutation).clusters.realizes
    (joined M two supported permutation atom).first.1
private abbrev secondRealization (atom : M.1.data.incidence.OAtom) :=
  (boundary M two supported permutation).clusters.realizes
    (joined M two supported permutation atom).second.1

private def nativePairLines (atom : M.1.data.incidence.OAtom) :
    (nativeM M two supported permutation).molecule.data.incidence.Line ×
      (nativeM M two supported permutation).molecule.data.incidence.Line :=
  (((firstRealization M two supported permutation atom).lineEquiv
      (firstLocalLine M two supported permutation atom)).1,
    ((secondRealization M two supported permutation atom).lineEquiv
      (secondLocalLine M two supported permutation atom)).1)

private def nativePairLabels (atom : M.1.data.incidence.OAtom) :=
  ((molecules M two supported permutation atom).first.particleLabel
      (firstLocalLine M two supported permutation atom),
    (molecules M two supported permutation atom).second.particleLabel
      (secondLocalLine M two supported permutation atom))

private def sourceDataIso : MoleculeDataIso M.1.data
    (nativeM M two supported permutation).molecule.data :=
  (presentation M two supported permutation).noneIso.dataIso

private def sourcePairLines (atom : M.1.data.incidence.OAtom) :
    M.1.data.incidence.Line × M.1.data.incidence.Line :=
  let equiv := (sourceDataIso M two supported permutation).incidenceIso.lineEquiv
  (equiv.symm (nativePairLines M two supported permutation atom).1,
    equiv.symm (nativePairLines M two supported permutation atom).2)

/-- The same literal native physical pair used by the existing orbit event.
Its chart and original joined-pair physical labels are retained. -/
def actualSingleOOrbitPhasePair (atom : M.1.data.incidence.OAtom) {d : ℕ}
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) :
    PhasePoint d × PhasePoint d :=
  Section14ActualSingleOWeight.actualSingleONativePair
    (split M two supported permutation) (small M two supported permutation)
    (marking M two supported permutation) (roots M two supported permutation) none
    (actualSingleOOrbitLayerOAtom M two supported permutation atom) initial

private theorem nativePairLabels_ne (atom : M.1.data.incidence.OAtom) :
    (nativePairLabels M two supported permutation atom).1 ≠
      (nativePairLabels M two supported permutation atom).2 := by
  intro same
  have firstMember : (nativePairLabels M two supported permutation atom).1 ∈
      (molecules M two supported permutation atom).first.particleSet :=
    (molecules M two supported permutation atom).first.particleLabel_mem
      (firstLocalLine M two supported permutation atom)
  have secondMember : (nativePairLabels M two supported permutation atom).1 ∈
      (molecules M two supported permutation atom).second.particleSet := by
    rw [same]
    exact (molecules M two supported permutation atom).second.particleLabel_mem
      (secondLocalLine M two supported permutation atom)
  exact (Finset.disjoint_left.mp
    (molecules M two supported permutation atom).particleSets_disjoint) firstMember secondMember

private theorem nativePairLines_ne (atom : M.1.data.incidence.OAtom) :
    (nativePairLines M two supported permutation atom).1 ≠
      (nativePairLines M two supported permutation atom).2 := by
  intro same
  apply nativePairLabels_ne M two supported permutation atom
  apply Subtype.ext
  exact ((firstRealization M two supported permutation atom).label_eq
    (firstLocalLine M two supported permutation atom)).trans
      ((congrArg (nativeM M two supported permutation).molecule.labels same).trans
        ((secondRealization M two supported permutation atom).label_eq
          (secondLocalLine M two supported permutation atom)).symm)

private theorem physical_phase_read {d : ℕ}
    (initial : Configuration d (nativeM M two supported permutation).molecule.data.incidence.lineCount)
    (line : (nativeM M two supported permutation).molecule.data.incidence.Line)
    (label : Definition46ParticleLabel M.1.data.incidence.particleLineNumber)
    (sameLabel : (nativeM M two supported permutation).molecule.labels line = label.1) :
    (canonicalProductCoordinates (nativeM M two supported permutation)
      (bounds M two supported permutation) d).symm (initial, 0) label = initial line.val := by
  let localM := nativeM M two supported permutation
  let localBounds := bounds M two supported permutation
  let chart := canonicalProductCoordinates localM localBounds d
  have physical : (⟨localM.molecule.labels line, localBounds line⟩ :
      Definition46ParticleLabel M.1.data.incidence.particleLineNumber) = label :=
    Subtype.ext sameLabel
  have inputRead : canonicalPhysicalInput localM localBounds (chart.symm (initial, 0)) = initial :=
    (canonicalProductCoordinates_fst localM localBounds _).symm.trans
      (congrArg Prod.fst (chart.apply_symm_apply (initial, 0)))
  exact (congrArg (fun physical => chart.symm (initial, 0) physical) physical).symm.trans
    ((canonicalPhysicalInput_line localM localBounds (chart.symm (initial, 0)) line).symm.trans
      (congrArg (fun input => input line.val) inputRead))

private theorem nativePair_line_read (atom : M.1.data.incidence.OAtom) {d : ℕ}
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) :
    actualSingleOOrbitPhasePair M two supported permutation atom initial =
      (initial (nativePairLines M two supported permutation atom).1.val,
        initial (nativePairLines M two supported permutation atom).2.val) := by
  change ((canonicalProductCoordinates (nativeM M two supported permutation)
      (bounds M two supported permutation) d).symm (initial, 0)
      (nativePairLabels M two supported permutation atom).1,
    (canonicalProductCoordinates (nativeM M two supported permutation)
      (bounds M two supported permutation) d).symm (initial, 0)
      (nativePairLabels M two supported permutation atom).2) = _
  apply Prod.ext
  · exact physical_phase_read M two supported permutation initial
      (nativePairLines M two supported permutation atom).1
      (nativePairLabels M two supported permutation atom).1
      ((firstRealization M two supported permutation atom).label_eq
        (firstLocalLine M two supported permutation atom)).symm
  · exact physical_phase_read M two supported permutation initial
      (nativePairLines M two supported permutation atom).2
      (nativePairLabels M two supported permutation atom).2
      ((secondRealization M two supported permutation atom).label_eq
        (secondLocalLine M two supported permutation atom)).symm

private theorem configurationEquiv_symm_line_read {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ}
    (initial : Configuration d target.incidence.lineCount) (line : target.incidence.Line) :
    iso.configurationEquiv d initial (iso.incidenceIso.lineEquiv.symm line).val = initial line.val := by
  rw [iso.configurationEquiv_apply, iso.lineFinEquiv_apply]
  have read : Identity.equivFin.symm (iso.incidenceIso.lineEquiv.symm line).val =
      iso.incidenceIso.lineEquiv.symm line :=
    Identity.equivFin.symm_apply_apply (iso.incidenceIso.lineEquiv.symm line)
  rw [read, Equiv.apply_symm_apply]

private theorem sourcePair_line_read (atom : M.1.data.incidence.OAtom) {d : ℕ}
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) :
    actualSingleOOrbitPhasePair M two supported permutation atom initial =
      ((sourceDataIso M two supported permutation).configurationEquiv d initial
          (sourcePairLines M two supported permutation atom).1.val,
        (sourceDataIso M two supported permutation).configurationEquiv d initial
          (sourcePairLines M two supported permutation atom).2.val) := by
  rw [nativePair_line_read]
  exact Prod.ext
    (configurationEquiv_symm_line_read (sourceDataIso M two supported permutation) initial
      (nativePairLines M two supported permutation atom).1).symm
    (configurationEquiv_symm_line_read (sourceDataIso M two supported permutation) initial
      (nativePairLines M two supported permutation atom).2).symm

private theorem original_line_cases
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    (branches : M.1.data.incidence.Definition73AtomBranchPresentation atom.1)
    (line : M.1.data.incidence.Line) :
    line = M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomFirst) ∨
      line = M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomSecond) := by
  let first := M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomFirst)
  let second := M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomSecond)
  let ports : M.1.data.incidence.BottomPortPair atom.1 :=
    ⟨branches.bottomFirst, branches.bottomSecond, branches.bottomFirst_ne_second,
      branches.bottomPortsAt_eq_pair⟩
  have distinct : first ≠ second := ports.lineOfPortEdge_ne M.1.wellFormed.linePathWellFormed
  have pairCard : ({first, second} : Finset M.1.data.incidence.Line).card = 2 := by
    simp [distinct]
  have fullCard : (Finset.univ : Finset M.1.data.incidence.Line).card = 2 := by
    simpa only [Finset.card_univ, Identity.card] using
      Section14ActualOneAtomGeometry.actualF_oneAtom_lineCount M one
  have whole : ({first, second} : Finset M.1.data.incidence.Line) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
  have member : line ∈ ({first, second} : Finset M.1.data.incidence.Line) := by
    rw [whole]
    exact Finset.mem_univ line
  simpa only [Finset.mem_insert, Finset.mem_singleton] using member

/-- Read any genuine original atom presentation in its original branch
order, on the source configuration supplied by the exact none data map.
The configuration equivalence maps target native inputs to source inputs. -/
def actualSingleOOriginalBranchPhasePair (atom : M.1.data.incidence.OAtom)
    (branches : M.1.data.incidence.Definition73AtomBranchPresentation atom.1) {d : ℕ}
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) :
    PhasePoint d × PhasePoint d :=
  let original := (sourceDataIso M two supported permutation).configurationEquiv d initial
  (original (M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomFirst)).val,
    original (M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomSecond)).val)

/-- The actual physical pair is the original genuine branch pair in the
same order or swapped. Both alternatives are produced from real carriers;
no equality of independently chosen ordered ports is assumed. -/
theorem actualSingleOOrbitPhasePair_eq_or_swap
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    (branches : M.1.data.incidence.Definition73AtomBranchPresentation atom.1) {d : ℕ}
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) :
    actualSingleOOrbitPhasePair M two supported permutation atom initial =
        actualSingleOOriginalBranchPhasePair M two supported permutation atom branches initial ∨
      actualSingleOOrbitPhasePair M two supported permutation atom initial =
        Prod.swap (actualSingleOOriginalBranchPhasePair M two supported permutation atom branches initial) := by
  have distinct : (sourcePairLines M two supported permutation atom).1 ≠
      (sourcePairLines M two supported permutation atom).2 := by
    intro same
    apply nativePairLines_ne M two supported permutation atom
    exact (sourceDataIso M two supported permutation).incidenceIso.lineEquiv.symm.injective same
  rcases original_line_cases M one atom branches
      (sourcePairLines M two supported permutation atom).1 with first | first
  · rcases original_line_cases M one atom branches
        (sourcePairLines M two supported permutation atom).2 with second | second
    · exact (distinct (first.trans second.symm)).elim
    · left
      rw [sourcePair_line_read, first, second]
      rfl
  · rcases original_line_cases M one atom branches
        (sourcePairLines M two supported permutation atom).2 with second | second
    · right
      rw [sourcePair_line_read, first, second]
      rfl
    · exact (distinct (first.trans second.symm)).elim

private def strictIncomingContact {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (phases : PhasePoint d × PhasePoint d) : Prop :=
  ∃ time ∈ Set.Ioo (0 : ℝ) (tau.1 : ℝ),
    time ∈ definition73IncomingTimes (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
    ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon

private theorem strictIncomingContact_swap_iff {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (phases : PhasePoint d × PhasePoint d) :
    strictIncomingContact epsilon tau (Prod.swap phases) ↔ strictIncomingContact epsilon tau phases := by
  have positionSwap : phases.2.1 - phases.1.1 = -(phases.1.1 - phases.2.1) := by abel
  have velocitySwap : phases.2.2 - phases.1.2 = -(phases.1.2 - phases.2.2) := by abel
  unfold strictIncomingContact
  simp only [Prod.fst_swap, Prod.snd_swap, positionSwap, velocitySwap,
    definition73IncomingTimes_neg_neg, smul_neg, ← neg_add, norm_neg]

/-- The original strict incoming event in the supplied genuine branch
order, retaining the exact open physical layer clock. -/
def actualSingleOOriginalBranchIncomingContact (atom : M.1.data.incidence.OAtom)
    (branches : M.1.data.incidence.Definition73AtomBranchPresentation atom.1)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) : Prop :=
  strictIncomingContact epsilon tau
    (actualSingleOOriginalBranchPhasePair M two supported permutation atom branches initial)

/-- The existing actual orbit event reads the original two-branch strict
incoming event pointwise. Swapping the produced pair preserves the same
time, incoming qualification and radius; no root-first order is imposed. -/
theorem actualSingleOOrbitIncomingContact_iff_originalBranch
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    (branches : M.1.data.incidence.Definition73AtomBranchPresentation atom.1)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) :
    actualSingleOOrbitIncomingContact M two supported permutation atom epsilon tau initial ↔
      actualSingleOOriginalBranchIncomingContact M two supported permutation atom branches epsilon tau initial := by
  change strictIncomingContact epsilon tau
    (actualSingleOOrbitPhasePair M two supported permutation atom initial) ↔ _
  rcases actualSingleOOrbitPhasePair_eq_or_swap M two supported permutation one atom branches initial with
    same | swapped
  · rw [same]
    rfl
  · rw [swapped]
    exact strictIncomingContact_swap_iff epsilon tau _

end
end Boltzmann.HardSphere.Section14ActualSingleOPairCoordinates
