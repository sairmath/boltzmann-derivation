module

public import Boltzmann.Molecule.Section14FixedTopSpineOrderProof
public import Boltzmann.Molecule.Section14FixedTopSpineFlatProofOSite
public import Boltzmann.Molecule.Section14FixedTopOSiteGeometry
public import Boltzmann.Molecule.Section14FixedTopSpineOfTally

/-!
# The fixed ports of the terminals of a sided spine: proof of F3 (node B4f)

Locked arXiv:2408.07818v3, Definition 8.3(2) (printed pp. 68--70), Definition 8.16
and (8.7) (printed p. 74), and the sided spines of Section 14.3 Point 5 (printed
pp. 176--177).

`sidedSpineFixedPorts : SidedSpineFixedPortsStatement` (F3). Induction on the spine.

* A terminal of the free subtree: the induction hypothesis, carried to the source
  through the literal free-output decoders (`fixedPortRHS_free`): visibility of the
  decoded earlier atoms (`section14SeesCut_freeOutput_iff`), atom kinds, sides,
  serial pairs and original fixed ends are read through the decoders, and the
  decoded peel order, cut at the decoded atom, is the free peel order cut at the
  atom (the site comes last).
* The leaf terminal of a peel at `site`: the atoms before the site are all other
  atoms (`leafSet`, by F2's completeness), so seeing them is carrying a bond in
  the current molecule (`fixedPortRHS_site`). In the single-site cut a non-bond
  port keeps its form; a bond port is the class's fixed copy, except the top bond
  of a serial O line, which is the free member of the simple pair
  (`leafCondition_top` for a childless site, `leafCondition_bottom` for a
  parentless site, `leafCondition_oSite` for an O site).
* The innermost molecule (at most one atom): no atom precedes, only original
  fixed ends are fixed (`fixedPorts_base`).

Uses the single-site cut geometry of `Section14FixedTopOSiteGeometry`, the
free-output visibility of `Section14FixedTopSpineOfTally`, and F2
(`sidedSpineOrder`). No law and no estimate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopSpineFixedPortsProof

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open Section14FixedTopSpineFlatProof Section14FixedTopSpineOrderProof Section14FixedTopOSite

noncomputable section

/-- The right-hand side of F3 at an original port, with an atom set `E`. -/
def FixedPortRHS (M : RawIncidence) (E : Finset M.Atom) (q : M.Port) : Prop :=
  (M.Section14SeesCut E q ∧
      ¬ (M.atomKind (M.portAtom q) = .O ∧ M.portSide q = .top ∧
        ∃ r : M.Port, M.SerialPortsAt q r ∧ M.Section14SeesCut E r)) ∨
    M.edgeForm (M.portEdge q) = .nonemptyEnd .fixed

/-- A `takeWhile` stopping inside the first part ignores the second part. -/
theorem takeWhile_append_of_mem {α : Type*} {p : α → Bool} {first second : List α} {x : α}
    (member : x ∈ first) (stop : p x = false) :
    (first ++ second).takeWhile p = first.takeWhile p := by
  induction first with
  | nil => cases member
  | cons y rest ih =>
      rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons]
      cases hy : p y with
      | false => rfl
      | true =>
          rcases List.mem_cons.mp member with same | inside
          · rw [← same, stop] at hy
            cases hy
          · simp only [ih inside]

/-! ## The free side of a peel -/

section Free

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

/-- **F3's right-hand side through a free output.** For a free-output port whose
atom is listed, the right-hand side read in the source with the decoded list and
the site appended is the right-hand side read in the free output. -/
theorem fixedPortRHS_free
    (atoms : List (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom)
    (port : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Port)
    (member : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.portAtom port ∈
      atoms) :
    FixedPortRHS data.incidence
        ((atoms.map (fun atom =>
            (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++
          [site]).takeWhile (· ≠ data.incidence.portAtom
            (generalCutOutputPortEquiv data wf (Finset.univ.erase site) true port).val)).toFinset
        (generalCutOutputPortEquiv data wf (Finset.univ.erase site) true port).val ↔
      FixedPortRHS (generalCutOutputData data wf (Finset.univ.erase site) true).incidence
        (atoms.takeWhile (· ≠ (generalCutOutputData data wf (Finset.univ.erase site)
          true).incidence.portAtom port)).toFinset port := by
  obtain ⟨kind, owner, _, sideMap, serialMap⟩ :=
    RawIncidence.p1218_actual_output_literal_decoders data wf (Finset.univ.erase site) true
  let decode := fun atom : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom =>
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val
  let ports := generalCutOutputPortEquiv data wf (Finset.univ.erase site) true
  let owned := (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.portAtom port
  let E := (atoms.takeWhile (· ≠ owned)).toFinset
  have decodeInjective : Function.Injective decode := free_decode_injective site
  have atomRead : data.incidence.portAtom (ports port).val = decode owned := owner port
  have listRead : (atoms.map decode ++ [site]).takeWhile (· ≠ decode owned) =
      (atoms.takeWhile (· ≠ owned)).map decode := by
    rw [takeWhile_append_of_mem (x := decode owned) (List.mem_map_of_mem member) (by simp),
      List.takeWhile_map]
    congr 2
    funext other
    simp only [Function.comp_apply, ne_eq, decide_eq_decide]
    exact not_congr ⟨fun same => decodeInjective same, fun same => same ▸ rfl⟩
  have setRead : ((atoms.map decode ++ [site]).takeWhile
      (· ≠ data.incidence.portAtom (ports port).val)).toFinset = E.image decode := by
    rw [atomRead, listRead]
    ext b
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, E]
  have seesRead := fun other =>
    (section14SeesCut_freeOutput_iff data wf (Finset.univ.erase site) E other).symm
  change FixedPortRHS data.incidence ((atoms.map decode ++ [site]).takeWhile
      (· ≠ data.incidence.portAtom (ports port).val)).toFinset (ports port).val ↔
    FixedPortRHS (generalCutOutputData data wf (Finset.univ.erase site) true).incidence E port
  rw [setRead]
  unfold FixedPortRHS
  refine or_congr (and_congr (seesRead port) (not_congr (and_congr ?_ (and_congr ?_ ?_))))
    (freeOutput_fixed_iff data wf (Finset.univ.erase site) port).symm
  · rw [atomRead]
    exact (kind owned).symm ▸ Iff.rfl
  · rw [sideMap port]
  · constructor
    · rintro ⟨other, serial, sees⟩
      have atOwner : data.incidence.portAtom other = decode owned := serial.1.symm.trans atomRead
      have inside : decide (data.incidence.portAtom other ∈ Finset.univ.erase site) = true := by
        apply decide_eq_true
        rw [atOwner]
        exact Finset.mem_erase.mpr ⟨free_decode_ne site owned, Finset.mem_univ _⟩
      refine ⟨ports.symm ⟨other, inside⟩, ?_, ?_⟩
      · apply (serialMap port _).mpr
        rw [show (ports (ports.symm ⟨other, inside⟩)).val = other by
          rw [Equiv.apply_symm_apply]]
        exact serial
      · apply (seesRead _).mp
        rw [show (ports (ports.symm ⟨other, inside⟩)).val = other by
          rw [Equiv.apply_symm_apply]]
        exact sees
    · rintro ⟨other, serial, sees⟩
      exact ⟨(ports other).val, (serialMap port other).mp serial, (seesRead other).mpr sees⟩

end Free

/-! ## The leaf of a peel -/

section Leaf

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

/-- The leaf condition at a port of the site, read on bonds of the current molecule. -/
def LeafCondition (q : data.incidence.Port) : Prop :=
  (data.incidence.edgeForm (data.incidence.portEdge q) = .bond ∧
      ¬ (data.incidence.atomKind site = .O ∧ data.incidence.portSide q = .top ∧
        ∃ r : data.incidence.Port, data.incidence.SerialPortsAt q r ∧
          data.incidence.edgeForm (data.incidence.portEdge r) = .bond)) ∨
    data.incidence.edgeForm (data.incidence.portEdge q) = .nonemptyEnd .fixed

/-- The atoms before the site are all the other atoms. -/
theorem leafSet
    (atoms : List (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom)
    (complete : ∀ atom, atom ∈ atoms) :
    ((atoms.map (fun atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++
      [site]).takeWhile (· ≠ site)).toFinset = Finset.univ.erase site := by
  rw [List.takeWhile_append_of_pos (fun other inside => by
    obtain ⟨atom, _, rfl⟩ := List.mem_map.mp inside
    exact decide_eq_true (free_decode_ne site atom))]
  ext b
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_erase, Finset.mem_univ,
    and_true, List.takeWhile_cons, List.takeWhile_nil]
  constructor
  · rintro (⟨atom, _, rfl⟩ | inside)
    · exact free_decode_ne site atom
    · simp at inside
  · intro different
    obtain ⟨preimage, rfl⟩ := exists_free_decode (wf := wf) site b different
    exact Or.inl ⟨preimage, complete preimage, rfl⟩

include wf in
/-- At a port of the site with all other atoms cut, F3's right-hand side is the
leaf condition. -/
theorem fixedPortRHS_site (q : data.incidence.Port) (atSite : data.incidence.portAtom q = site) :
    FixedPortRHS data.incidence (Finset.univ.erase site) q ↔ LeafCondition data site q := by
  have sees : ∀ r : data.incidence.Port, data.incidence.portAtom r = site →
      (data.incidence.Section14SeesCut (Finset.univ.erase site) r ↔
        data.incidence.edgeForm (data.incidence.portEdge r) = .bond) := by
    intro r atR
    rw [← atR]
    exact RawIncidence.section14SeesCut_univ_erase_iff wf.linePathWellFormed wf.parentAcyclic r
  unfold FixedPortRHS LeafCondition
  rw [sees q atSite, atSite]
  refine or_congr (and_congr Iff.rfl (not_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)))) Iff.rfl
  exact exists_congr fun r => and_congr_right fun serial => sees r (serial.1.symm.trans atSite)

/-- A non-bond port of the site keeps its form in the leaf, and the leaf condition
reads that form. -/
theorem leafCondition_notBond (q : data.incidence.Port) (atSite : data.incidence.portAtom q = site)
    (notBond : data.incidence.edgeForm (data.incidence.portEdge q) ≠ .bond) :
    ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
        ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
          (leafPort data wf site q atSite)) = .nonemptyEnd .fixed ↔
      LeafCondition data site q) := by
  rw [leafPort_edgeForm_end data wf site q atSite notBond]
  unfold LeafCondition
  constructor
  · exact Or.inr
  · rintro (⟨bond, _⟩ | fixedForm)
    · exact absurd bond notBond
    · exact fixedForm

/-- **The leaf of a top peel** (childless site). -/
theorem leafCondition_top (childless : Childless data site) (q : data.incidence.Port)
    (atSite : data.incidence.portAtom q = site) :
    ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
        ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
          (leafPort data wf site q atSite)) = .nonemptyEnd .fixed ↔
      LeafCondition data site q) := by
  by_cases bond : data.incidence.edgeForm (data.incidence.portEdge q) = .bond
  · have top : data.incidence.portSide q = .top := childless q atSite bond
    have copyForm : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
        ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
          (leafPort data wf site q atSite)) = .nonemptyEnd .fixed := by
      obtain ⟨copy, routed⟩ := site_affectedClassPortEdge data wf site childless
        (portClass data wf site atSite bond) (portInClass data wf site atSite bond)
        (by rw [portInClass_val]; exact atSite)
      rw [leafPort_edgeForm, site_bond_portEdge data wf site atSite bond, routed]
      exact copy_edgeForm data wf site _ copy
    refine iff_of_true copyForm (Or.inl ⟨bond, ?_⟩)
    rintro ⟨_, _, r, serial, rBond⟩
    have atR : data.incidence.portAtom r = site := serial.1.symm.trans atSite
    have rTop := childless r atR rBond
    exact serial.2.1 (top.trans rTop.symm)
  · exact leafCondition_notBond data wf site q atSite bond

/-- **The leaf of a bottom peel** (parentless site). -/
theorem leafCondition_bottom (parentless : Parentless data site) (q : data.incidence.Port)
    (atSite : data.incidence.portAtom q = site) :
    ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
        ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
          (leafPort data wf site q atSite)) = .nonemptyEnd .fixed ↔
      LeafCondition data site q) := by
  by_cases bond : data.incidence.edgeForm (data.incidence.portEdge q) = .bond
  · have bottom : data.incidence.portSide q = .bottom := parentless q atSite bond
    refine iff_of_true (leafPort_edgeForm_bottomBond data wf site q atSite bond bottom)
      (Or.inl ⟨bond, ?_⟩)
    rintro ⟨_, top, _⟩
    rw [bottom] at top
    cases top
  · exact leafCondition_notBond data wf site q atSite bond

/-- **The leaf of an O peel** (O-atom site): a top bond over a bottom bond is the
free member of the simple pair, every other bond is a copy. -/
theorem leafCondition_oSite (kindO : data.incidence.atomKind site = .O) (q : data.incidence.Port)
    (atSite : data.incidence.portAtom q = site) :
    ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
        ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
          (leafPort data wf site q atSite)) = .nonemptyEnd .fixed ↔
      LeafCondition data site q) := by
  by_cases bond : data.incidence.edgeForm (data.incidence.portEdge q) = .bond
  · cases side : data.incidence.portSide q with
    | bottom =>
        refine iff_of_true (leafPort_edgeForm_bottomBond data wf site q atSite bond side)
          (Or.inl ⟨bond, ?_⟩)
        rintro ⟨_, top, _⟩
        rw [side] at top
        cases top
    | top =>
        have topMember : q ∈ data.incidence.topPortsAt site :=
          (data.incidence.mem_topPortsAt _ _).mpr ⟨atSite, side⟩
        obtain ⟨partner, pair, unique⟩ :=
          data.incidence.existsUnique_definition73BottomPort_of_topPort wf.linePathWellFormed
            topMember
        have partnerData := (data.incidence.mem_bottomPortsAt _ _).mp pair.1
        have serial : data.incidence.SerialPortsAt q partner := by
          refine ⟨atSite.trans partnerData.1.symm, ?_, pair.2.2.symm⟩
          rw [side, partnerData.2]
          exact fun equal => Side.noConfusion equal
        have onlyPartner : ∀ r : data.incidence.Port, data.incidence.SerialPortsAt q r →
            r = partner := by
          intro r serialR
          have pairR := serialPair_of_serialPortsAt data serialR side
          rw [atSite] at pairR
          exact unique r pairR
        by_cases partnerBond : data.incidence.edgeForm (data.incidence.portEdge partner) = .bond
        · have lt := (siteIndex_lt_iff_serial_bond data wf site kindO atSite bond side serial).mpr
            partnerBond
          rw [leafPort_edgeForm_internal data wf site q atSite bond side lt]
          refine iff_of_false (fun equal => EdgeForm.noConfusion equal
            (fun status => EndStatus.noConfusion status)) ?_
          rintro (⟨_, notException⟩ | fixedForm)
          · exact notException ⟨kindO, side, partner, serial, partnerBond⟩
          · rw [bond] at fixedForm
            exact EdgeForm.noConfusion fixedForm
        · have endpoint : ¬ (siteIndex data wf site (portClass data wf site atSite bond)).val <
              (RawIncidence.OvSegment.bondEdgesHighToLow
                (RawIncidence.OvSegment.AffectedSegmentPorts.canonicalOriginalSegment
                  wf.linePathWellFormed (portClass data wf site atSite bond).val)).length :=
            fun lt => partnerBond
              ((siteIndex_lt_iff_serial_bond data wf site kindO atSite bond side serial).mp lt)
          refine iff_of_true (leafPort_edgeForm_topCopy data wf site q atSite bond side endpoint)
            (Or.inl ⟨bond, ?_⟩)
          rintro ⟨_, _, r, serialR, rBond⟩
          rw [onlyPartner r serialR] at rBond
          exact partnerBond rBond
  · exact leafCondition_notBond data wf site q atSite bond

/-- **F3 at the leaf terminal of a peel**, from the leaf condition of its kind. -/
theorem fixedPorts_leaf
    (atoms : List (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom)
    (complete : ∀ atom, atom ∈ atoms)
    (leafIff : ∀ (q : data.incidence.Port) (atSite : data.incidence.portAtom q = site),
      ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
          ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
            (leafPort data wf site q atSite)) = .nonemptyEnd .fixed ↔
        LeafCondition data site q))
    (component : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.MoleculeComponent)
    (p : (componentRestrictionData (generalCutOutputData data wf (Finset.univ.erase site) false)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
      {component}).incidence.Port) :
    (componentRestrictionData (generalCutOutputData data wf (Finset.univ.erase site) false)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
        {component}).incidence.edgeForm
        ((componentRestrictionData (generalCutOutputData data wf (Finset.univ.erase site) false)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
          {component}).incidence.portEdge p) = .nonemptyEnd .fixed ↔
      FixedPortRHS data.incidence
        ((atoms.map (fun atom =>
            (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++
          [site]).takeWhile (· ≠ data.incidence.portAtom
            (generalCutOutputPortEquiv data wf (Finset.univ.erase site) false
              ((canonicalComponentRestrictionRealization
                (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
                {component}).portEquiv.symm p).val).val)).toFinset
        (generalCutOutputPortEquiv data wf (Finset.univ.erase site) false
          ((canonicalComponentRestrictionRealization
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            {component}).portEquiv.symm p).val).val := by
  let leafPortOf := ((canonicalComponentRestrictionRealization
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
    {component}).portEquiv.symm p).val
  have atSite := leaf_port_atSite data wf site leafPortOf
  have back := leafPort_of_original data wf site leafPortOf
  rw [realization_portForm (canonicalComponentRestrictionRealization
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false) {component}) p]
  change (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
      ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
        leafPortOf) = _ ↔ _
  rw [← back, leafIff _ atSite, atSite, leafSet data wf site atoms complete,
    fixedPortRHS_site data wf site _ atSite]

end Leaf

/-! ## The innermost molecule -/

/-- **F3 at a terminal of the innermost molecule** (at most one atom): no atom
precedes, so only original fixed ends are fixed. -/
theorem fixedPorts_base (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1) (component : data.incidence.MoleculeComponent)
    (p : (componentRestrictionData data wf {component}).incidence.Port) :
    (componentRestrictionData data wf {component}).incidence.edgeForm
        ((componentRestrictionData data wf {component}).incidence.portEdge p) =
        .nonemptyEnd .fixed ↔
      FixedPortRHS data.incidence
        (((Finset.univ : Finset data.incidence.Atom).toList.takeWhile
          (· ≠ data.incidence.portAtom
            ((canonicalComponentRestrictionRealization wf {component}).portEquiv.symm p).val)).toFinset)
        ((canonicalComponentRestrictionRealization wf {component}).portEquiv.symm p).val := by
  have single : Subsingleton data.incidence.Atom :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Identity.card] using small)
  rw [realization_portForm (canonicalComponentRestrictionRealization wf {component}) p]
  unfold FixedPortRHS
  constructor
  · exact Or.inr
  · rintro (⟨⟨b, _, different, _⟩, _⟩ | fixedForm)
    · exact absurd (Subsingleton.elim _ _) different
    · exact fixedForm

end

end Boltzmann.Molecule.Section14FixedTopSpineFixedPortsProof

namespace Boltzmann.Molecule.Section14FixedTopCutStepLaw

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open Section14FixedTopSpineFixedPortsProof

/-- **F3 holds.** -/
theorem sidedSpineFixedPorts : SidedSpineFixedPortsStatement := by
  intro data wf tree spine
  induction spine with
  | leaf data dataWf =>
      intro _ small t p
      exact fixedPorts_base data dataWf small t p
  | @peelTop data dataWf site childless free next ih =>
      intro noEmpty small t p
      have freeNoEmpty := ActualEmptyCutCollapse.generalCutOutput_noEmpty data dataWf noEmpty
        (Finset.univ.erase site) true
      have complete := (Section14FixedTopSpineOrderProof.sidedSpineOrder next freeNoEmpty small).2.2.1
      cases t with
      | inl t =>
          exact (ih freeNoEmpty small t p).trans (fixedPortRHS_free data dataWf site
            (sidedSpineAtoms next) (Section14TerminalWitnessReadback.originalPort free t p)
            (complete _)).symm
      | inr t =>
          exact fixedPorts_leaf data dataWf site (sidedSpineAtoms next) complete
            (leafCondition_top data dataWf site childless) t p
  | @peelBottom data dataWf site parentless noFixed free next ih =>
      intro noEmpty small t p
      have freeNoEmpty := ActualEmptyCutCollapse.generalCutOutput_noEmpty data dataWf noEmpty
        (Finset.univ.erase site) true
      have complete := (Section14FixedTopSpineOrderProof.sidedSpineOrder next freeNoEmpty small).2.2.1
      cases t with
      | inl t =>
          exact (ih freeNoEmpty small t p).trans (fixedPortRHS_free data dataWf site
            (sidedSpineAtoms next) (Section14TerminalWitnessReadback.originalPort free t p)
            (complete _)).symm
      | inr t =>
          exact fixedPorts_leaf data dataWf site (sidedSpineAtoms next) complete
            (leafCondition_bottom data dataWf site parentless) t p
  | @peelO data dataWf site oSite free next ih =>
      intro noEmpty small t p
      have freeNoEmpty := ActualEmptyCutCollapse.generalCutOutput_noEmpty data dataWf noEmpty
        (Finset.univ.erase site) true
      have complete := (Section14FixedTopSpineOrderProof.sidedSpineOrder next freeNoEmpty small).2.2.1
      cases t with
      | inl t =>
          exact (ih freeNoEmpty small t p).trans (fixedPortRHS_free data dataWf site
            (sidedSpineAtoms next) (Section14TerminalWitnessReadback.originalPort free t p)
            (complete _)).symm
      | inr t =>
          exact fixedPorts_leaf data dataWf site (sidedSpineAtoms next) complete
            (leafCondition_oSite data dataWf site oSite.1) t p

end Boltzmann.Molecule.Section14FixedTopCutStepLaw
