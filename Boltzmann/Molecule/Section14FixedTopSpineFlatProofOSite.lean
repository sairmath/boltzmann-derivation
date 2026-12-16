module

public import Boltzmann.Molecule.Section14FixedTopCutStepLaw
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedGeometry
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Cutting.CutRegular

/-!
# Flattening a sided spine, III: the fixed ends of an O-site leaf (node B4f)

Locked arXiv:2408.07818v3, Definition 8.3(2) (printed pp. 68--70) and the O-site
peels of Section 14.3 Point 5 (printed pp. 176--177).

Cut every atom but an O-atom `site` as free (`OSitePeel`) from a source whose
fixed ends are all top ends. On a line through the site:

* if both serial ports carry bonds, the site is an interior unselected atom of
  the ordered segment model, and its top port is routed to the free member of
  the simple pair (`oSite_serial_top_not_fixed`);
* if the top port carries an original end over a bottom bond, `OSitePeel` says
  this end is not fixed;
* if the bottom port carries an original end, it is a free bottom end (all
  original fixed ends are top ends).

Hence (`oSiteLeaf_topFree`) in the single-atom fixed output, the bottom end
serial to a fixed top end is never fixed: this is exactly what the pinned O law
needs to read back its fixed tuple. Also: `realization_serialPair` and
`realization_portForm` (component restrictions decode serial pairs and edge
forms) and `fixedOutput_atom_site`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopSpineFlatProof

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.OriginalPortBridge RawIncidence.OvSegment.OriginalCutIncidence
open RawIncidence.OvSegment.OriginalCutArity RawIncidence.OvSegment.GeneralCutOriginalFactors
open MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open Definition812OrderedCut

noncomputable section

section OSite

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

/-- At an O site, the TOP port of a line carrying a bond on both sides is routed to
the free member of the simple pair of the ordered cut: its whole-cut edge is not fixed. -/
theorem oSite_serial_top_not_fixed (kindO : data.incidence.atomKind site = .O)
    (bottom top : data.incidence.Port)
    (pair : data.incidence.Definition73SerialPairAt site bottom top)
    (bottomBond : data.incidence.edgeForm (data.incidence.portEdge bottom) = .bond)
    (topBond : data.incidence.edgeForm (data.incidence.portEdge top) = .bond) :
    (generalCutData data wf (Finset.univ.erase site)).incidence.edgeForm
        ((generalCutData data wf (Finset.univ.erase site)).incidence.portEdge top) ≠
      .nonemptyEnd .fixed := by
  have bottomData := (data.incidence.mem_bottomPortsAt site bottom).mp pair.1
  have topData := (data.incidence.mem_topPortsAt site top).mp pair.2.1
  by_cases affected : OriginalPortAffected wf.linePathWellFormed (Finset.univ.erase site) top
  · let cls : AffectedOriginalClass wf.linePathWellFormed (Finset.univ.erase site) :=
      ⟨data.incidence.maximalOvSegmentOf (data.incidence.portEdge top), affected.2⟩
    let segment := canonicalOriginalSegment wf.linePathWellFormed cls.val
    let hmax := canonicalOriginalSegment_isMaximal wf.linePathWellFormed cls.val
    let atomsNonempty := affectedClass_atoms_nonempty wf.linePathWellFormed
      (Finset.univ.erase site) cls
    let A := originalSelectedIndices wf.linePathWellFormed wf.parentAcyclic segment hmax
      atomsNonempty (Finset.univ.erase site)
    let topPort : OriginalBondPort segment :=
      affectedPortInCanonicalSegment wf.linePathWellFormed (Finset.univ.erase site) top affected
    have serialPorts : data.incidence.SerialPortsAt top bottom := by
      refine ⟨topData.1.trans bottomData.1.symm, ?_, pair.2.2.symm⟩
      rw [topData.2, bottomData.2]
      exact fun equal => Side.noConfusion equal
    have sameSegment : data.incidence.SameMaximalOvSegment (data.incidence.portEdge top)
        (data.incidence.portEdge bottom) :=
      data.incidence.sameMaximalOvSegment_of_serialPortsAt (by rw [topData.1]; exact kindO)
        serialPorts
    let bottomBondEdge : data.incidence.BondEdge := ⟨data.incidence.portEdge bottom, bottomBond⟩
    have bottomMember : bottomBondEdge ∈ segment.bondsInSegment := by
      apply (mem_bondsInSegment _ bottomBondEdge).mpr
      apply List.mem_toFinset.mp
      rw [canonicalOriginalSegment_edges]
      exact (data.incidence.mem_maximalOvSegmentEdges _ _).mpr sameSegment
    let bottomPort : OriginalBondPort segment := ⟨bottom, ⟨⟨bottomBondEdge, bottomMember⟩, rfl⟩⟩
    have topSide := orderedOriginalBondPortEquiv_symm_side wf.linePathWellFormed segment topPort
    have topAtom := orderedOriginalBondPortEquiv_symm_atom wf.linePathWellFormed wf.parentAcyclic
      segment hmax atomsNonempty topPort
    have bottomSide := orderedOriginalBondPortEquiv_symm_side wf.linePathWellFormed segment
      bottomPort
    have bottomAtom := orderedOriginalBondPortEquiv_symm_atom wf.linePathWellFormed
      wf.parentAcyclic segment hmax atomsNonempty bottomPort
    have sameIndex : ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm
        topPort).val.1 =
        ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm bottomPort).val.1 :=
      (atomBondCountIndexEquiv wf.linePathWellFormed wf.parentAcyclic segment hmax
        atomsNonempty).injective (Subtype.ext (topAtom.trans (topData.1.trans
          (bottomData.1.symm.trans bottomAtom.symm))))
    have bounded : ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm
        bottomPort).val.1.val < (bondEdgesHighToLow segment).length := by
      have valid := ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm
        bottomPort).property
      generalize ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm
        bottomPort) = ordered at valid bottomSide
      rcases ordered with ⟨⟨index, side⟩, valid'⟩
      change side = data.incidence.portSide bottom at bottomSide
      rw [bottomData.2] at bottomSide
      subst bottomSide
      exact valid'
    have unselected : ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm
        topPort).val.1 ∉ A := by
      intro member
      have selected := (mem_originalSelectedIndices wf.linePathWellFormed wf.parentAcyclic
        segment hmax atomsNonempty (Finset.univ.erase site) _).mp member
      rw [topAtom] at selected
      have atSite : data.incidence.portAtom top ∈ Finset.univ.erase site := selected
      rw [topData.1] at atSite
      exact (Finset.mem_erase.mp atSite).1 rfl
    rw [sameIndex.symm] at bounded
    have routed : (generalCutData data wf (Finset.univ.erase site)).incidence.portEdge top =
        generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic (Finset.univ.erase site)
          (Sum.inr ⟨cls, affectedClassPortEdge wf.linePathWellFormed wf.parentAcyclic
            (Finset.univ.erase site) cls topPort⟩) :=
      generalCutRaw_portEdge_affected wf.linePathWellFormed wf.parentAcyclic
        (Finset.univ.erase site) ⟨cls, topPort⟩
    change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic (Finset.univ.erase site)).edgeForm
      ((generalCutData data wf (Finset.univ.erase site)).incidence.portEdge top) ≠ _
    rw [routed, generalCutRaw_edgeForm_named]
    change EdgeFormData.edgeForm A _ (Incidence.portEdge A _
      ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm topPort)) ≠ _
    generalize ((orderedOriginalBondPortEquiv wf.linePathWellFormed segment).symm
      topPort) = ordered at topSide bounded unselected
    rcases ordered with ⟨⟨index, side⟩, valid⟩
    change side = data.incidence.portSide top at topSide
    rw [topData.2] at topSide
    subst topSide
    rw [show (⟨(index, Side.top), valid⟩ : Incidence.OrderedPort (bondEdgesHighToLow segment).length) =
      Incidence.topPort index valid from rfl,
      Incidence.portEdge_unselected_internal_top A _ index unselected valid bounded]
    exact fun equal => EdgeForm.noConfusion equal (fun status => EndStatus.noConfusion status)
  · have untouched := generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic
      (Finset.univ.erase site) top affected
    change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic (Finset.univ.erase site)).edgeForm
      ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic (Finset.univ.erase site)).portEdge
        top) ≠ _
    rw [untouched, generalCutRaw_untouched_edgeForm]
    change data.incidence.edgeForm (data.incidence.portEdge top) ≠ _
    rw [topBond]
    exact fun equal => EdgeForm.noConfusion equal

/-- **O-site geometry on the whole cut.** For a fixed-top source and an O-site peel,
the bottom port serial to a site top port whose whole-cut edge is fixed carries no
fixed whole-cut edge. -/
theorem oSite_whole_topFree (fixedAreTop : FixedEndsAreTop data) (oSite : OSitePeel data site)
    (bottom top : data.incidence.Port)
    (pair : data.incidence.Definition73SerialPairAt site bottom top)
    (topFixed : (generalCutData data wf (Finset.univ.erase site)).incidence.edgeForm
        ((generalCutData data wf (Finset.univ.erase site)).incidence.portEdge top) =
      .nonemptyEnd .fixed) :
    (generalCutData data wf (Finset.univ.erase site)).incidence.edgeForm
        ((generalCutData data wf (Finset.univ.erase site)).incidence.portEdge bottom) ≠
      .nonemptyEnd .fixed := by
  have bottomData := (data.incidence.mem_bottomPortsAt site bottom).mp pair.1
  have topData := (data.incidence.mem_topPortsAt site top).mp pair.2.1
  intro bottomFixed
  by_cases bottomBond : data.incidence.edgeForm (data.incidence.portEdge bottom) = .bond
  · by_cases topBond : data.incidence.edgeForm (data.incidence.portEdge top) = .bond
    · exact oSite_serial_top_not_fixed data wf site oSite.1 bottom top pair bottomBond topBond
        topFixed
    · have inherited := generalCutRaw_inherited_portForm wf.linePathWellFormed wf.parentAcyclic
        (Finset.univ.erase site) top topBond
      have original : data.incidence.edgeForm (data.incidence.portEdge top) =
          .nonemptyEnd .fixed := inherited.symm.trans topFixed
      have serialPorts : data.incidence.SerialPortsAt top bottom := by
        refine ⟨topData.1.trans bottomData.1.symm, ?_, pair.2.2.symm⟩
        rw [topData.2, bottomData.2]
        exact fun equal => Side.noConfusion equal
      exact oSite.2.2 top bottom topData.1 serialPorts bottomData.2 bottomBond original
  · have inherited := generalCutRaw_inherited_portForm wf.linePathWellFormed wf.parentAcyclic
      (Finset.univ.erase site) bottom bottomBond
    have original : data.incidence.edgeForm (data.incidence.portEdge bottom) =
        .nonemptyEnd .fixed := inherited.symm.trans bottomFixed
    have isTop := fixedAreTop _ ((data.incidence.mem_fixedEndEdges _).mpr original)
    obtain ⟨_, empty | ⟨other, otherMember, otherSide⟩⟩ := (data.incidence.isTopEnd_iff _).mp isTop
    · rw [original] at empty
      exact EdgeForm.noConfusion empty
    · have arity := wf.linePathWellFormed.nonemptyEndArity _ .fixed original
      have own : bottom ∈ data.incidence.portsOfEdge (data.incidence.portEdge bottom) :=
        (data.incidence.mem_portsOfEdge _ _).mpr rfl
      have same : other = bottom := Finset.card_le_one.mp arity.le other otherMember bottom own
      rw [same, bottomData.2] at otherSide
      exact Side.noConfusion otherSide

end OSite

section Realization

variable {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
  (realization : ComponentRestrictionRealization source target components)

/-- A component restriction decodes target serial pairs to source serial pairs. -/
theorem realization_serialPair {atom : target.incidence.Atom} {bottom top : target.incidence.Port}
    (pair : target.incidence.Definition73SerialPairAt atom bottom top) :
    source.incidence.Definition73SerialPairAt (realization.atomEquiv.symm atom).1
      (realization.portEquiv.symm bottom).1 (realization.portEquiv.symm top).1 := by
  have atomRead : ∀ port : target.incidence.Port,
      source.incidence.portAtom (realization.portEquiv.symm port).1 =
        (realization.atomEquiv.symm (target.incidence.portAtom port)).1 := by
    intro port
    have mapped := realization.portAtom_map (realization.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
    rfl
  have sideRead : ∀ port : target.incidence.Port,
      source.incidence.portSide (realization.portEquiv.symm port).1 =
        target.incidence.portSide port := by
    intro port
    have mapped := realization.portSide_map (realization.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at mapped
    exact mapped.symm
  have lineRead : ∀ port : target.incidence.Port,
      source.incidence.lineOfEdge (source.incidence.portEdge (realization.portEquiv.symm port).1) =
        (realization.lineEquiv.symm
          (target.incidence.lineOfEdge (target.incidence.portEdge port))).1 := by
    intro port
    have edgeMapped := realization.portEdge_map (realization.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at edgeMapped
    rw [edgeMapped, realization.lineOfEdge_map, Equiv.symm_apply_apply]
    rfl
  have bottomData := (target.incidence.mem_bottomPortsAt atom bottom).mp pair.1
  have topData := (target.incidence.mem_topPortsAt atom top).mp pair.2.1
  refine ⟨(source.incidence.mem_bottomPortsAt _ _).mpr ⟨?_, ?_⟩,
    (source.incidence.mem_topPortsAt _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [atomRead, bottomData.1]
  · rw [sideRead, bottomData.2]
  · rw [atomRead, topData.1]
  · rw [sideRead, topData.2]
  · rw [lineRead, lineRead, pair.2.2]

/-- A component restriction keeps the edge form at every port. -/
theorem realization_portForm (port : target.incidence.Port) :
    target.incidence.edgeForm (target.incidence.portEdge port) =
      source.incidence.edgeForm (source.incidence.portEdge (realization.portEquiv.symm port).1) := by
  have mapped := realization.portEdge_map (realization.portEquiv.symm port)
  rw [Equiv.apply_symm_apply] at mapped
  rw [mapped, realization.edgeForm_map]
  rfl

end Realization

section OSiteLeaf

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

/-- The only atom of the fixed output of a single-site cut decodes to the site. -/
theorem fixedOutput_atom_site
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom) :
    ((generalCutOutputRealization data wf (Finset.univ.erase site) false).atomEquiv.symm atom).1 =
      site := by
  have member := (generalCutOutput_atom_mem_iff data wf (Finset.univ.erase site) false _).mp
    ((generalCutOutputRealization data wf (Finset.univ.erase site) false).atomEquiv.symm atom).2
  have read : @Eq data.incidence.Atom
      ((generalCutOutputRealization data wf (Finset.univ.erase site) false).atomEquiv.symm
        atom).1 site := by
    simpa using member
  exact read

/-- **O-site leaf geometry.** In the leaf of an O-site peel of a fixed-top source,
the bottom end serial to a fixed top end is not fixed. -/
theorem oSiteLeaf_topFree (fixedAreTop : FixedEndsAreTop data) (oSite : OSitePeel data site)
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom)
    (bottom top : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Port)
    (pair : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Definition73SerialPairAt
      atom bottom top)
    (topFixed : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge top ∈
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.fixedEndEdges) :
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge bottom ∉
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.fixedEndEdges := by
  let realization := generalCutOutputRealization data wf (Finset.univ.erase site) false
  have wholePair := realization_serialPair realization pair
  have dataPair := (generalCut_definition73SerialPairAt_iff wf.linePathWellFormed wf.parentAcyclic
    (Finset.univ.erase site) _ _ _).mp wholePair
  rw [fixedOutput_atom_site data wf site atom] at dataPair
  intro bottomFixed
  apply oSite_whole_topFree data wf site fixedAreTop oSite _ _ dataPair
  · rw [← realization_portForm realization]
    exact (MoleculeData.incidence _ |>.mem_fixedEndEdges _).mp topFixed
  · rw [← realization_portForm realization]
    exact (MoleculeData.incidence _ |>.mem_fixedEndEdges _).mp bottomFixed

end OSiteLeaf

end

end Boltzmann.Molecule.Section14FixedTopSpineFlatProof
