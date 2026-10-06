module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526SplitBoundary

/-!
# Restriction-choice independence for physical equation (5.26)

The passage from the created molecule in equation (5.25) to the retained and
discarded pair in equation (5.26) uses standalone realizations of two exact
whole-component restrictions.  Those standalone molecules contain fresh
finite carrier names, but the names are not mathematical choices.

This file proves that any two realizations of the same whole-component
restriction are exactly isomorphic.  If their labels are both transported
from the common source, the isomorphism preserves every physical particle
label.  The result remains true after rerooting by a fixed physical label
set.  Consequently, for one fixed certified creation trace, any two supplied
retained/discarded restriction realizations produce the same strict physical
equation-(5.26) quotient class.

The theorem removes dependence on the standalone restriction carriers and
their commuting certificates.  It does not compare different creation
traces or schedules, and it does not prove that restriction realizations
exist.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ComponentRestrictionRealization

variable {source firstTarget secondTarget : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

private def rawIsoOfCommonSource
    (first : ComponentRestrictionRealization source firstTarget components)
    (second : ComponentRestrictionRealization source secondTarget components) :
    RawIncidenceIso firstTarget.incidence secondTarget.incidence where
  atomEquiv := first.atomEquiv.symm.trans second.atomEquiv
  edgeEquiv := first.edgeEquiv.symm.trans second.edgeEquiv
  portEquiv := first.portEquiv.symm.trans second.portEquiv
  lineEquiv := first.lineEquiv.symm.trans second.lineEquiv
  linkEquiv := first.linkEquiv.symm.trans second.linkEquiv
  atomKind_map atom := by
    let sourceAtom := first.atomEquiv.symm atom
    exact (second.atomKind_map sourceAtom).trans (by
      simpa [sourceAtom] using (first.atomKind_map sourceAtom).symm)
  edgeForm_map edge := by
    let sourceEdge := first.edgeEquiv.symm edge
    exact (second.edgeForm_map sourceEdge).trans (by
      simpa [sourceEdge] using (first.edgeForm_map sourceEdge).symm)
  portEdge_map port := by
    let sourcePort := first.portEquiv.symm port
    change secondTarget.incidence.portEdge (second.portEquiv sourcePort) =
      second.edgeEquiv (first.edgeEquiv.symm
        (firstTarget.incidence.portEdge port))
    rw [second.portEdge_map]
    apply congrArg second.edgeEquiv
    apply first.edgeEquiv.injective
    simpa [sourcePort] using (first.portEdge_map sourcePort).symm
  portAtom_map port := by
    let sourcePort := first.portEquiv.symm port
    change secondTarget.incidence.portAtom (second.portEquiv sourcePort) =
      second.atomEquiv (first.atomEquiv.symm
        (firstTarget.incidence.portAtom port))
    rw [second.portAtom_map]
    apply congrArg second.atomEquiv
    apply first.atomEquiv.injective
    simpa [sourcePort] using (first.portAtom_map sourcePort).symm
  portSide_map port := by
    let sourcePort := first.portEquiv.symm port
    exact (second.portSide_map sourcePort).trans (by
      simpa [sourcePort] using (first.portSide_map sourcePort).symm)
  lineOfEdge_map edge := by
    let sourceEdge := first.edgeEquiv.symm edge
    change secondTarget.incidence.lineOfEdge (second.edgeEquiv sourceEdge) =
      second.lineEquiv (first.lineEquiv.symm
        (firstTarget.incidence.lineOfEdge edge))
    rw [second.lineOfEdge_map]
    apply congrArg second.lineEquiv
    apply first.lineEquiv.injective
    simpa [sourceEdge] using (first.lineOfEdge_map sourceEdge).symm

/-- Two standalone realizations of one exact whole-component restriction are
canonically isomorphic through their common selected-source carriers. -/
def dataIsoOfCommonSource
    (first : ComponentRestrictionRealization source firstTarget components)
    (second : ComponentRestrictionRealization source secondTarget components) :
    MoleculeDataIso firstTarget secondTarget where
  incidenceIso := rawIsoOfCommonSource first second
  bounds_eq := first.bounds_eq.symm.trans second.bounds_eq
  atomLayer_map atom := by
    let sourceAtom := first.atomEquiv.symm atom
    change (secondTarget.layers.atomLayer (second.atomEquiv sourceAtom)).1 =
      (firstTarget.layers.atomLayer atom).1
    rw [second.atomLayer_map]
    have hfirst := first.atomLayer_map sourceAtom
    simpa [sourceAtom] using congrArg Subtype.val hfirst.symm
  startLayer_map line := by
    let sourceLine := first.lineEquiv.symm line
    change (secondTarget.layers.startLayer (second.lineEquiv sourceLine)).1 =
      (firstTarget.layers.startLayer line).1
    rw [second.startLayer_map]
    have hfirst := first.startLayer_map sourceLine
    simpa [sourceLine] using congrArg Subtype.val hfirst.symm
  finishLayer_map line := by
    let sourceLine := first.lineEquiv.symm line
    change FinishLayer.exactCode
        (secondTarget.layers.finishLayer (second.lineEquiv sourceLine)) =
      FinishLayer.exactCode (firstTarget.layers.finishLayer line)
    rw [second.finishLayer_map, FinishLayer.exactCode_cast]
    have hfirst := first.finishLayer_map sourceLine
    simpa [sourceLine] using congrArg FinishLayer.exactCode hfirst.symm
  linkEnds_map link := by
    let sourceLink := first.linkEquiv.symm link
    change secondTarget.links.linkEnds (second.linkEquiv sourceLink) =
      Sym2.map (rawIsoOfCommonSource first second).bottomEndEquiv
        (firstTarget.links.linkEnds link)
    rw [second.linkEnds_map]
    have hfirst := first.linkEnds_map sourceLink
    have hsourceLink : first.linkEquiv sourceLink = link :=
      first.linkEquiv.apply_symm_apply link
    rw [hsourceLink] at hfirst
    rw [hfirst]
    induction sourceLink.linkEnds using Sym2.inductionOn with
    | _ firstEnd secondEnd =>
        apply Sym2.eq_iff.mpr
        left
        constructor
        · apply Subtype.ext
          rw [second.bottomEndEquiv_edge]
          apply congrArg second.edgeEquiv
          apply first.edgeEquiv.injective
          rw [first.bottomEndEquiv_edge]
          simp
        · apply Subtype.ext
          rw [second.bottomEndEquiv_edge]
          apply congrArg second.edgeEquiv
          apply first.edgeEquiv.injective
          rw [first.bottomEndEquiv_edge]
          simp

/-- If two standalone component restrictions inherit their line labels from
the same source labeling, their canonical restriction isomorphism preserves
every physical label. -/
def physicalIsoOfCommonSource
    {firstTarget secondTarget : LabeledMolecule}
    (first : ComponentRestrictionRealization
      source firstTarget.data components)
    (second : ComponentRestrictionRealization
      source secondTarget.data components)
    (sourceLabels : LineLabeling source.incidence ℕ)
    (firstLabel_map : ∀ line,
      firstTarget.labels (first.lineEquiv line) = sourceLabels line.1)
    (secondLabel_map : ∀ line,
      secondTarget.labels (second.lineEquiv line) = sourceLabels line.1) :
    PhysicalLabeledMoleculeIso firstTarget secondTarget where
  dataIso := first.dataIsoOfCommonSource second
  label_map line := by
    let sourceLine := first.lineEquiv.symm line
    change secondTarget.labels (second.lineEquiv sourceLine) =
      firstTarget.labels line
    exact (secondLabel_map sourceLine).trans (by
      simpa [sourceLine] using (firstLabel_map sourceLine).symm)

end ComponentRestrictionRealization

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Physical isomorphism after external rerooting -/

/-- Rerooting two physically isomorphic labeled molecules by the same set of
physical labels preserves the full physical isomorphism. -/
def definition57RerootPhysicalLabeledMoleculeIso
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (rootLabels : Finset ℕ) :
    PhysicalLabeledMoleculeIso
      (definition57RerootLabeledMolecule source rootLabels)
      (definition57RerootLabeledMolecule target rootLabels) := by
  let rawIso : RawIncidenceIso
      (definition57RerootLabeledMolecule source rootLabels).data.incidence
      (definition57RerootLabeledMolecule target rootLabels).data.incidence :=
    iso.dataIso.incidenceIso
  refine
    { dataIso :=
        { incidenceIso := rawIso
          bounds_eq := iso.dataIso.bounds_eq
          atomLayer_map := ?_
          startLayer_map := ?_
          finishLayer_map := ?_
          linkEnds_map := ?_ }
      label_map := ?_ }
  · intro atom
    exact iso.dataIso.atomLayer_map atom
  · intro line
    exact iso.dataIso.startLayer_map line
  · intro line
    change source.data.incidence.Line at line
    change FinishLayer.exactCode
        (if target.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈ rootLabels then
          .rootSentinel else .physical target.data.layers.bounds.top) =
      FinishLayer.exactCode
        (if source.labels line ∈ rootLabels then
          .rootSentinel else .physical source.data.layers.bounds.top)
    have hlabel : target.labels (iso.dataIso.incidenceIso.lineEquiv line) =
        source.labels line := iso.label_map line
    rw [hlabel]
    by_cases hroot : source.labels line ∈ rootLabels
    · simp [hroot]
    · simp only [hroot, ite_false, FinishLayer.exactCode_physical,
        LayerBounds.top]
      exact congrArg some iso.dataIso.ellHi_eq.symm
  · intro link
    change target.data.links.linkEnds
        (iso.dataIso.incidenceIso.linkEquiv link) =
      Sym2.map iso.dataIso.incidenceIso.bottomEndEquiv
        (source.data.links.linkEnds link)
    exact iso.dataIso.linkEnds_map link
  · intro line
    change source.data.incidence.Line at line
    change target.labels (iso.dataIso.incidenceIso.lineEquiv line) =
      source.labels line
    exact iso.label_map line

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-- Any two retained restriction realizations over one fixed creation trace
are physically isomorphic after the common external-root rerooting. -/
def retainedWithExternalRootsPhysicalIso
    (first second :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    PhysicalLabeledMoleculeIso first.retainedWithExternalRoots
      second.retainedWithExternalRoots :=
  definition57RerootPhysicalLabeledMoleculeIso
    (first.retainedRestriction.physicalIsoOfCommonSource
      second.retainedRestriction target.labels
      first.retainedLabel_map second.retainedLabel_map)
    (Finset.Icc 1 s)

/-- Any two discarded restriction realizations over one fixed creation trace
are physically isomorphic without further rerooting. -/
def discardedPhysicalIso
    (first second :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    PhysicalLabeledMoleculeIso first.discarded second.discarded :=
  first.discardedRestriction.physicalIsoOfCommonSource
    second.discardedRestriction target.labels
    first.discardedLabel_map second.discardedLabel_map

end Definition510RetainedDiscardedRestrictionRealization

/-! ## Independence of the physical pair class -/

/-- Package one fixed physical source, schedule, trace, and supplied
restriction realization as the existing exact split boundary. -/
def definition510Equation526PhysicalSplitBoundaryOfRealization
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (realization : Definition510RetainedDiscardedRestrictionRealization
      source.2.1 trace) :
    Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N where
  source := source
  two_le_Lambda := two_le_Lambda
  schedule := schedule
  trace := trace
  realization := realization

/-- The strict physical pair quotient in equation (5.26) is independent of
the standalone retained/discarded restriction realization, once the physical
source, schedule, and certified creation trace are fixed. -/
theorem definition510Equation526PhysicalPairClass_eq_of_commonTrace
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (first second : Definition510RetainedDiscardedRestrictionRealization
      source.2.1 trace) :
    (definition510Equation526PhysicalSplitBoundaryOfRealization
        source two_le_Lambda schedule trace first).physicalEquation526PairClass =
      (definition510Equation526PhysicalSplitBoundaryOfRealization
        source two_le_Lambda schedule trace second).physicalEquation526PairClass := by
  apply (definition510Equation526PhysicalPairClass_eq_iff _ _).mpr
  exact
    ⟨⟨first.retainedWithExternalRootsPhysicalIso second⟩,
      ⟨first.discardedPhysicalIso second⟩⟩

end

end Boltzmann.HardSphere
