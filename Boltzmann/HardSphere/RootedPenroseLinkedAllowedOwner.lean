module

public import Boltzmann.HardSphere.RootedPenroseActualComponentOwner
public import Boltzmann.HardSphere.ExactPenroseEquation529PhysicalSplitRetainedPresentation
public import Boltzmann.HardSphere.Definition529AllowedPrimeComponentOwnership
public import Boltzmann.Molecule.ComponentRestrictionComponentLineReader

/-!
# Actual original AL-prime endpoint owners for a linked retained boundary

Locked source: Proposition 5.10, printed pages 42--47, especially (5.22)
and (5.29); Definition 5.14 and Remark 5.15 on printed page 49. The existing
physical split link supplies a full equation-(5.29) boundary and equality
of its retained molecule with the actual split output. We do NOT construct
that boundary, strengthen the link, or supply any new alignment premise.

Injective physical labels force the boundary's line embedding to be the
actual restriction-line decoder followed by the creation trace. The
existing source-deleted-edge-on-line law therefore determines the ORIGINAL
graph-component owner of each endpoint. Both AL-prime source-edge readers
then give the stored canonical Definition-5.14 owner, independently of any
serial-edge position or exact possible-pair order transport.

All dependent carrier transport below uses the proved retained-molecule
equality. No unordered-pair orientation, physical local-edge equivalence,
interaction-context construction or full operator factorization is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem actualOwnerMolecule_label_cast
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (first second : Definition57ExactFAtRoot parameters ell Q) (equal : first = second)
    (line : first.1.data.incidence.Line) :
    first.1.labels line = second.1.labels
      (cast (congrArg (fun M => M.1.data.incidence.Line) equal) line) := by
  subst second
  rfl

private theorem actualGraphOwner_retainedLine_of_eq
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (Hprev : Finset ℕ) (M : Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s))
    (equal : M = split.retainedOwnerMolecule small) (line : M.1.data.incidence.Line) :
    cast (congrArg (fun A => Option (Definition514SingleRoot A Hprev)) equal.symm)
      (split.actualGraphComponentOwner small Hprev
        (((definition510RootedTruncatedPenroseData
          (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt
          split.source.2.1.1).componentOf
            ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfLine
                (definition510Equation525PhysicalUnderlyingBase split.source.1).1.wellFormed.lineEndWellFormed
                (split.trace.chain.lineToStartEquiv
                  (split.realization.retainedRestriction.lineEquiv.symm
                    (cast (congrArg (fun A => A.1.data.incidence.Line) equal) line)).1)))) =
      definition514ActualComponentOwner M Hprev
        (definition57ExactComponentOfLine M.1 line) := by
  subst M
  simp only [cast_eq]
  apply (split.actualGraphComponentOwner_retainedLine_eq_iff small Hprev line _).mpr
  exact (definition514ActualComponentOwner_eq_iff (split.retainedOwnerMolecule small) Hprev
    (definition57ExactComponentOfLine (split.retainedOwnerMolecule small).1 line) _).mp rfl

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
    split.realization.retainedWithExternalRoots}

/-- The existing link equality identifies the SAME two regular retained
molecules, including their dependent component and single-root carriers. -/
theorem retainedOwnerMolecule_eq
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau) :
    link.realization.retainedExactFAtRoot =
      split.retainedOwnerMolecule link.realization.regular := by
  apply Subtype.ext
  exact congrArg (fun M : Definition57OneLayerMolecule ell => M.molecule) link.retained_eq

/-- Physical-label injectivity forces the actual line ancestry. This does
not identify serial edge positions on that particle line. -/
theorem lineEmbedding_eq_actualTrace
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (line : link.realization.retained.molecule.data.incidence.Line) :
    link.realization.lineEmbedding line =
      split.trace.chain.lineToStartEquiv
        (split.realization.retainedRestriction.lineEquiv.symm
          (cast (congrArg (fun M => M.1.data.incidence.Line)
            link.retainedOwnerMolecule_eq) line)).1 := by
  apply (definition510BaseLineLabeling
    (definition510Equation525PhysicalUnderlyingBase split.source.1)).injective
  rw [← link.realization.lineLabel_eq]
  let mapped := cast (congrArg (fun M => M.1.data.incidence.Line)
    link.retainedOwnerMolecule_eq) line
  calc
    link.realization.retained.molecule.labels line =
        split.realization.retained.labels mapped :=
      actualOwnerMolecule_label_cast link.realization.retainedExactFAtRoot
        (split.retainedOwnerMolecule link.realization.regular)
        link.retainedOwnerMolecule_eq line
    _ = split.source.2.2.1.labels
        (split.realization.retainedRestriction.lineEquiv.symm mapped).1 := by
      have label := split.realization.retainedLabel_map
        (split.realization.retainedRestriction.lineEquiv.symm mapped)
      simpa only [Equiv.apply_symm_apply] using label
    _ = _ := split.trace.chain.label_lineToStartEquiv
      (split.realization.retainedRestriction.lineEquiv.symm mapped).1

/-- The constructed original-graph owner, transported back to the linked
boundary's literal single-root carrier by the PROVED molecule equality. -/
def graphComponentOwner
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ)
    (component : ((definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt
      split.source.2.1.1).Component) :
    Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev) :=
  cast (congrArg (fun M => Option (Definition514SingleRoot M Hprev))
    link.retainedOwnerMolecule_eq.symm)
    (split.actualGraphComponentOwner link.realization.regular Hprev component)

/-- Any actual retained cluster-edge endpoint has the same owner as the
ORIGINAL base component of its supplied source-deleted edge. Only the
proved line ancestry is needed, not a new raw-edge-position identity. -/
theorem graphComponentOwner_sourceDeletedEdge
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ) (endpoint : Definition57ExactClusterEdge link.realization.retained) :
    link.graphComponentOwner Hprev
        (((definition510RootedTruncatedPenroseData
          (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt
          split.source.2.1.1).componentOf
            ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge
              (link.realization.sourceDeletedEdge endpoint.2.1))) =
      definition514ActualComponentOwner link.realization.retainedExactFAtRoot Hprev
        (definition57ExactComponentOfCluster link.realization.retained.molecule endpoint.1) := by
  obtain ⟨representative, member, clusterEq⟩ := endpoint.2.2
  let line := link.realization.retained.molecule.data.incidence.lineOfEdge representative
  have sourceLine :
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.lineOfEdge
        (link.realization.sourceDeletedEdge endpoint.2.1) =
      link.realization.lineEmbedding line :=
    link.realization.sourceDeletedEdge_on_line endpoint.2.1 line
      ⟨representative, member, rfl⟩
  have componentEq :
      definition57ExactComponentOfCluster link.realization.retained.molecule endpoint.1 =
      definition57ExactComponentOfLine link.realization.retained.molecule line := by
    change link.realization.retained.molecule.data.incidence.deletedClusterOfEdge representative =
      endpoint.1 at clusterEq
    exact (congrArg
      link.realization.retained.molecule.data.incidence.deletedClusterToMoleculeComponent
      clusterEq.symm).trans
      (link.realization.retained.molecule.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
          link.realization.retained.molecule.wellFormed.linePathWellFormed line representative rfl)
  unfold graphComponentOwner
  rw [definition510BaseClusterOfEdge_eq_clusterOfLine, sourceLine,
    link.lineEmbedding_eq_actualTrace line]
  exact (actualGraphOwner_retainedLine_of_eq split link.realization.regular Hprev
    link.realization.retainedExactFAtRoot link.retainedOwnerMolecule_eq line).trans
    (congrArg (definition514ActualComponentOwner link.realization.retainedExactFAtRoot Hprev)
      componentEq.symm)

/-- The FIRST original AL-prime endpoint has exactly the stored actual
Definition-5.14 owner. Its original edge is not replaced by another edge. -/
theorem graphComponentOwner_allowedPrime_first
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ)
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1) :
    link.graphComponentOwner Hprev
        (((definition510RootedTruncatedPenroseData
          (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt
          split.source.2.1.1).componentOf
            ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge
              index.1.firstEdge)) =
      link.realization.allowedPrimeComponentPart Hprev index := by
  rw [← link.realization.allowedPrimePair_first_source index,
    link.graphComponentOwner_sourceDeletedEdge Hprev]
  exact (definition514ActualComponentOwner_eq_iff link.realization.retainedExactFAtRoot Hprev
    _ _).mpr (link.realization.allowedPrime_clusterOwners_mem_component Hprev index).1

/-- The SECOND original AL-prime endpoint has the SAME stored owner; this
uses its own exact source-edge reader and the existing pair component law. -/
theorem graphComponentOwner_allowedPrime_second
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ)
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1) :
    link.graphComponentOwner Hprev
        (((definition510RootedTruncatedPenroseData
          (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt
          split.source.2.1.1).componentOf
            ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfEdge
              index.1.secondEdge)) =
      link.realization.allowedPrimeComponentPart Hprev index := by
  rw [← link.realization.allowedPrimePair_second_source index,
    link.graphComponentOwner_sourceDeletedEdge Hprev]
  exact (definition514ActualComponentOwner_eq_iff link.realization.retainedExactFAtRoot Hprev
    _ _).mpr (link.realization.allowedPrime_clusterOwners_mem_component Hprev index).2

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
