module

public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Molecule.ODeletionAtSiteCanonicalConstruction
public import Boltzmann.Molecule.ODeletionAutomaticNormalization

/-!
# Proposition 7.5: the smallest-O-atom deletion boundary

Locked source: arXiv:2408.07818v3, Proposition 7.5, proof part 3,
printed pages 65--67.

The source removes the smallest atom in a total descendant-before-ancestor
order.  If that atom is an O-atom, its two lower incident edges are free
bottom ends: a lower bond would exhibit a child, contradicting minimality.
The already proved canonical Definition-3.10 surgery can therefore delete
that O-atom.  This file records the exact local consequences required before
one can compare the source and target integrals:

* both lower branches are free source bottom ends;
* their images under the deletion's exact bottom-end equivalence are the two
  replacement edges;
* a bonded upper branch becomes a free bottom end, while a free upper branch
  becomes an empty end;
* fullness is preserved and the atom count decreases by exactly one; and
* under an explicit layer-compatible schedule and a source time tuple in the
  strict layered domain, the target receives the next induction parameters
  `ellMin = layer(current)` and `tMin = time(current)`.

This is deliberately only the O-atom branch of the structural induction
boundary.  It does not cover deletion of a C-atom, construct an inherited
target schedule, reindex the remaining time coordinates, compare trajectory
indicators, prove equations (7.13)/(7.15), or prove Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

/-- Exact source data for the smallest-O branch of Proposition 7.5's
induction.  The zero-index equation is retained as data rather than replacing
the dependent finite index by an untracked atom witness. -/
structure Definition75SmallestOAtomRemovalInput (source : MoleculeData) where
  wellFormed : source.WellFormed
  full : source.IsFull
  schedule : source.incidence.Definition73AtomLinearization
  index : Fin source.incidence.atomCount
  index_zero : index.1 = 0
  atom_isO : source.incidence.atomKind (schedule.atomAt index) = .O

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

/-- The literal atom at the zero schedule index. -/
def currentAtom : source.incidence.Atom :=
  input.schedule.atomAt input.index

@[simp]
theorem currentAtom_eq_atomAt :
    input.currentAtom = input.schedule.atomAt input.index :=
  rfl

/-- The same atom with its exact O-kind certificate. -/
def currentOAtom : source.incidence.OAtom :=
  ⟨input.currentAtom, input.atom_isO⟩

@[simp]
theorem currentOAtom_val : input.currentOAtom.1 = input.currentAtom :=
  rfl

/-- The automatically oriented Definition-3.10 deletion site at the smallest
O-atom. -/
noncomputable def site : ODeletionSite source.incidence :=
  oDeletionSiteOfOAtom source input.wellFormed input.currentOAtom

@[simp]
theorem site_atom : input.site.atom = input.currentAtom :=
  rfl

/-- The atom at index zero has no child in the paper's parent orientation. -/
theorem currentAtom_has_no_child
    (child : source.incidence.Atom) :
    ¬ source.incidence.Child child input.currentAtom := by
  intro hchild
  have hlt : input.schedule.indexOf child < input.index := by
    simpa [currentAtom] using
      input.schedule.indexOf_lt_of_parent hchild
  have hltNat : (input.schedule.indexOf child).1 < input.index.1 := hlt
  have hzero := input.index_zero
  omega

/-- Every edge incident on the bottom side of the zero-index atom is a free
nonempty end.  A bond would point to a child; fixed ends are excluded by
fullness, and empty ends cannot be incident to an atom. -/
theorem bottom_incident_edge_is_free
    {edge : source.incidence.Edge}
    (hbottom : source.incidence.EdgeAtAtomOnSide
      input.currentAtom .bottom edge) :
    source.incidence.edgeForm edge = .nonemptyEnd .free := by
  cases hform : source.incidence.edgeForm edge with
  | bond =>
      let bond : source.incidence.BondEdge := ⟨edge, hform⟩
      let child : source.incidence.Atom :=
        input.wellFormed.bondOrientation.childAtom bond
      have htop : source.incidence.EdgeAtAtomOnSide child .top edge :=
        (input.wellFormed.bondOrientation.parentVia_endpoints bond).2.2
      exact False.elim (input.currentAtom_has_no_child child
        ⟨edge, hform, hbottom, htop⟩)
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed =>
          exact False.elim
            ((source.incidence.isFull_iff_no_fixedEnd.mp input.full edge)
              hform)
  | emptyEnd =>
      exact False.elim
        (input.wellFormed.linePathWellFormed
          |>.not_edgeAtAtomOnSide_of_emptyEnd
            hform input.currentAtom .bottom hbottom)

/-- A bottom-incidence edge at the zero-index atom is consequently a literal
source bottom end, including its exact edge identity. -/
theorem bottom_incident_edge_is_bottomEnd
    {edge : source.incidence.Edge}
    (hbottom : source.incidence.EdgeAtAtomOnSide
      input.currentAtom .bottom edge) :
    source.incidence.IsBottomEnd edge := by
  have hfree := input.bottom_incident_edge_is_free hbottom
  rcases (source.incidence.edgeAtAtomOnSide_iff
      input.currentAtom .bottom edge).mp hbottom with
    ⟨port, _portAtom, portSide, portEdge⟩
  rw [source.incidence.isBottomEnd_iff]
  refine ⟨by simp [hfree], Or.inr ⟨port, ?_, portSide⟩⟩
  exact (source.incidence.mem_portsOfEdge edge port).mpr portEdge

/-- Slotwise form for the two displayed Definition-7.3 input branches. -/
theorem presentation_bottomEdgeAtSlot_is_free
    (presentations :
      source.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) :
    source.incidence.edgeForm
        ((presentations input.currentAtom).bottomEdgeAtSlot slot) =
      .nonemptyEnd .free :=
  input.bottom_incident_edge_is_free
    ((presentations input.currentAtom).bottomEdgeAtSlot_incidence slot)

/-- The first displayed Definition-7.3 lower branch is free. -/
theorem presentation_bottomFirst_is_free
    (presentations :
      source.incidence.Definition73AtomBranchPresentationFamily) :
    source.incidence.edgeForm
        (source.incidence.portEdge
          (presentations input.currentAtom).bottomFirst) =
      .nonemptyEnd .free := by
  simpa using input.presentation_bottomEdgeAtSlot_is_free presentations (0 : Fin 2)

/-- The second displayed Definition-7.3 lower branch is free. -/
theorem presentation_bottomSecond_is_free
    (presentations :
      source.incidence.Definition73AtomBranchPresentationFamily) :
    source.incidence.edgeForm
        (source.incidence.portEdge
          (presentations input.currentAtom).bottomSecond) =
      .nonemptyEnd .free := by
  simpa using input.presentation_bottomEdgeAtSlot_is_free presentations (1 : Fin 2)

/-- The first lower edge of the canonical deletion site is free. -/
theorem site_first_lower_is_free :
    source.incidence.edgeForm input.site.first.lower =
      .nonemptyEnd .free := by
  apply input.bottom_incident_edge_is_free
  simpa only [input.site_atom] using input.site.first.serial.1

/-- The second lower edge of the canonical deletion site is free. -/
theorem site_second_lower_is_free :
    source.incidence.edgeForm input.site.second.lower =
      .nonemptyEnd .free := by
  apply input.bottom_incident_edge_is_free
  simpa only [input.site_atom] using input.site.second.serial.1

/-- Fullness makes the automatically selected smallest-O site splice
admissible. -/
theorem site_spliceAdmissible : input.site.SpliceAdmissible :=
  oDeletionSiteOfOAtom_spliceAdmissible_of_full source
    input.wellFormed input.full input.currentOAtom

/-- The canonical certified deletion of the smallest O-atom. -/
noncomputable def deletionResult :
    ODeletionAtSiteResult source input.site :=
  canonicalODeletionAtSiteResult source input.site input.wellFormed
    input.site_spliceAdmissible

@[simp]
theorem deletionResult_site :
    input.deletionResult.deletion.site = input.site :=
  input.deletionResult.deletion_site

/-- The first lower edge, with its exact source bottom-end proof. -/
noncomputable def firstSourceBottomEnd : source.incidence.BottomEnd :=
  ⟨input.site.first.lower, input.bottom_incident_edge_is_bottomEnd (by
    simpa only [input.site_atom] using input.site.first.serial.1)⟩

/-- The second lower edge, with its exact source bottom-end proof. -/
noncomputable def secondSourceBottomEnd : source.incidence.BottomEnd :=
  ⟨input.site.second.lower, input.bottom_incident_edge_is_bottomEnd (by
    simpa only [input.site_atom] using input.site.second.serial.1)⟩

@[simp]
theorem firstSourceBottomEnd_val :
    input.firstSourceBottomEnd.1 = input.site.first.lower :=
  rfl

@[simp]
theorem secondSourceBottomEnd_val :
    input.secondSourceBottomEnd.1 = input.site.second.lower :=
  rfl

/-- The bottom-end equivalence sends the first source lower end to the first
replacement edge, with no quotient or carrier identification suppressed. -/
theorem bottomEndEquiv_firstSourceBottomEnd :
    (input.deletionResult.deletion.bottomEndEquiv
      input.firstSourceBottomEnd).1 =
      input.deletionResult.deletion.firstReplacement := by
  rw [input.deletionResult.deletion.bottomEndEquiv_edge]
  change input.deletionResult.deletion.edgeMap input.site.first.lower = _
  have hedge : input.deletionResult.deletion.site.first.lower =
      input.site.first.lower :=
    congrArg (fun chosen : ODeletionSite source.incidence =>
      chosen.first.lower) input.deletionResult_site
  exact (congrArg input.deletionResult.deletion.edgeMap hedge.symm).trans
    input.deletionResult.deletion.edgeMap_first_lower

/-- The bottom-end equivalence sends the second source lower end to the
second replacement edge. -/
theorem bottomEndEquiv_secondSourceBottomEnd :
    (input.deletionResult.deletion.bottomEndEquiv
      input.secondSourceBottomEnd).1 =
      input.deletionResult.deletion.secondReplacement := by
  rw [input.deletionResult.deletion.bottomEndEquiv_edge]
  change input.deletionResult.deletion.edgeMap input.site.second.lower = _
  have hedge : input.deletionResult.deletion.site.second.lower =
      input.site.second.lower :=
    congrArg (fun chosen : ODeletionSite source.incidence =>
      chosen.second.lower) input.deletionResult_site
  exact (congrArg input.deletionResult.deletion.edgeMap hedge.symm).trans
    input.deletionResult.deletion.edgeMap_second_lower

/-- The first replacement remains a literal target bottom end. -/
theorem firstReplacement_isBottomEnd :
    input.deletionResult.target.incidence.IsBottomEnd
      input.deletionResult.deletion.firstReplacement := by
  have hend := (input.deletionResult.deletion.bottomEndEquiv
    input.firstSourceBottomEnd).2
  rw [input.bottomEndEquiv_firstSourceBottomEnd] at hend
  exact hend

/-- The second replacement remains a literal target bottom end. -/
theorem secondReplacement_isBottomEnd :
    input.deletionResult.target.incidence.IsBottomEnd
      input.deletionResult.deletion.secondReplacement := by
  have hend := (input.deletionResult.deletion.bottomEndEquiv
    input.secondSourceBottomEnd).2
  rw [input.bottomEndEquiv_secondSourceBottomEnd] at hend
  exact hend

/-- If the first upper edge is a bond, the first replacement is exactly a
free bottom end. -/
theorem firstReplacement_is_free_bottomEnd_of_upper_bond
    (hupper : source.incidence.edgeForm input.site.first.upper = .bond) :
    input.deletionResult.target.incidence.edgeForm
        input.deletionResult.deletion.firstReplacement =
          .nonemptyEnd .free ∧
      input.deletionResult.target.incidence.IsBottomEnd
        input.deletionResult.deletion.firstReplacement := by
  have hLower : source.incidence.edgeForm
      input.deletionResult.deletion.site.first.lower =
        .nonemptyEnd .free := by
    rw [input.deletionResult_site]
    exact input.site_first_lower_is_free
  have hUpper : source.incidence.edgeForm
      input.deletionResult.deletion.site.first.upper = .bond := by
    rw [input.deletionResult_site]
    exact hupper
  exact ⟨input.deletionResult.deletion.firstReplacement_isFree_iff.mpr
      (Or.inr ⟨hLower, hUpper⟩),
    input.firstReplacement_isBottomEnd⟩

/-- If the second upper edge is a bond, the second replacement is exactly a
free bottom end. -/
theorem secondReplacement_is_free_bottomEnd_of_upper_bond
    (hupper : source.incidence.edgeForm input.site.second.upper = .bond) :
    input.deletionResult.target.incidence.edgeForm
        input.deletionResult.deletion.secondReplacement =
          .nonemptyEnd .free ∧
      input.deletionResult.target.incidence.IsBottomEnd
        input.deletionResult.deletion.secondReplacement := by
  have hLower : source.incidence.edgeForm
      input.deletionResult.deletion.site.second.lower =
        .nonemptyEnd .free := by
    rw [input.deletionResult_site]
    exact input.site_second_lower_is_free
  have hUpper : source.incidence.edgeForm
      input.deletionResult.deletion.site.second.upper = .bond := by
    rw [input.deletionResult_site]
    exact hupper
  exact ⟨input.deletionResult.deletion.secondReplacement_isFree_iff.mpr
      (Or.inr ⟨hLower, hUpper⟩),
    input.secondReplacement_isBottomEnd⟩

/-- If the first upper edge is itself free, the first replacement is exactly
an empty end. -/
theorem firstReplacement_is_emptyEnd_of_upper_free
    (hupper : source.incidence.edgeForm input.site.first.upper =
      .nonemptyEnd .free) :
    input.deletionResult.target.incidence.edgeForm
        input.deletionResult.deletion.firstReplacement = .emptyEnd := by
  apply input.deletionResult.deletion.firstReplacement_isEmptyEnd_iff.mpr
  rw [input.deletionResult_site]
  exact ⟨input.site_first_lower_is_free, hupper⟩

/-- If the second upper edge is itself free, the second replacement is
exactly an empty end. -/
theorem secondReplacement_is_emptyEnd_of_upper_free
    (hupper : source.incidence.edgeForm input.site.second.upper =
      .nonemptyEnd .free) :
    input.deletionResult.target.incidence.edgeForm
        input.deletionResult.deletion.secondReplacement = .emptyEnd := by
  apply input.deletionResult.deletion.secondReplacement_isEmptyEnd_iff.mpr
  rw [input.deletionResult_site]
  exact ⟨input.site_second_lower_is_free, hupper⟩

/-- The canonical target remains full. -/
theorem deletionTarget_isFull : input.deletionResult.target.IsFull :=
  input.deletionResult.deletion.target_isFull input.full

/-- Deleting the selected O-atom removes exactly one atom identity. -/
theorem deletionTarget_atomCount :
    input.deletionResult.target.incidence.atomCount =
      source.incidence.atomCount - 1 := by
  calc
    input.deletionResult.target.incidence.atomCount =
        Fintype.card input.deletionResult.target.incidence.Atom := by
      rw [Identity.card]
    _ = Fintype.card
        (RetainedODeletionAtom input.deletionResult.deletion.site) :=
      Fintype.card_congr input.deletionResult.deletion.atomEquiv.symm
    _ = Fintype.card source.incidence.Atom -
        Fintype.card {atom : source.incidence.Atom //
          atom = input.deletionResult.deletion.site.atom} :=
      Fintype.card_subtype_compl
        (fun atom : source.incidence.Atom =>
          atom = input.deletionResult.deletion.site.atom)
    _ = source.incidence.atomCount - 1 := by
      rw [Fintype.card_subtype_eq, Identity.card]

/-- The exact one-atom equation gives strict induction descent. -/
theorem deletionTarget_atomCount_lt :
    input.deletionResult.target.incidence.atomCount <
      source.incidence.atomCount := by
  rw [input.deletionTarget_atomCount]
  have hpositive : 0 < source.incidence.atomCount := by
    have hindex := input.index.isLt
    omega
  omega

/-- The exact auxiliary parameters for the target induction call.

Layer compatibility is an explicit hypothesis: a bare linear extension of
the parent order need not put incomparable atoms in nondecreasing numerical
layers.  Membership of the source tuple in the strict layered domain supplies
the current time's closed layer-window membership. -/
noncomputable def targetAuxiliaryTimeParameters
    (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.incidence)
    (lowestLayerPositive : 1 ≤ source.layers.bounds.ellLo)
    (layerCompatible : input.schedule.LayerCompatible source.layers)
    (times_mem : times ∈
      definition73RealAssociatedTimeDomain source.layers tau) :
    Definition75AuxiliaryTimeParameters
      input.deletionResult.target.layers tau where
  ellMin := (source.layers.atomLayer input.currentAtom).1
  ellMin_pos := lowestLayerPositive.trans
    (AtomLayer.lower_le (source.layers.atomLayer input.currentAtom))
  tMin := times input.currentAtom
  tMin_mem_layerWindow := by
    exact ⟨(times_mem.1 input.currentAtom).1.le,
      (times_mem.1 input.currentAtom).2.le⟩
  ellMin_le_atomLayer := by
    intro targetAtom
    let retained : RetainedODeletionAtom
        input.deletionResult.deletion.site :=
      input.deletionResult.deletion.atomEquiv.symm targetAtom
    have hindex : input.index ≤ input.schedule.indexOf retained.1 := by
      apply Fin.mk_le_mk.mpr
      rw [input.index_zero]
      exact Nat.zero_le _
    have hsourceLayer :
        (source.layers.atomLayer input.currentAtom).1 ≤
          (source.layers.atomLayer retained.1).1 := by
      simpa [currentAtom] using layerCompatible hindex
    have htargetAtom :
        input.deletionResult.deletion.atomEquiv retained = targetAtom :=
      input.deletionResult.deletion.atomEquiv.apply_symm_apply targetAtom
    have hlayerMap :
        (input.deletionResult.target.layers.atomLayer
          (input.deletionResult.deletion.atomEquiv retained)).1 =
        (source.layers.atomLayer retained.1).1 := by
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val
        (input.deletionResult.deletion.atomLayer_map retained)
    calc
      (source.layers.atomLayer input.currentAtom).1 ≤
          (source.layers.atomLayer retained.1).1 := hsourceLayer
      _ = (input.deletionResult.target.layers.atomLayer
          (input.deletionResult.deletion.atomEquiv retained)).1 :=
        hlayerMap.symm
      _ = (input.deletionResult.target.layers.atomLayer targetAtom).1 := by
        rw [htargetAtom]

@[simp]
theorem targetAuxiliaryTimeParameters_ellMin
    (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.incidence)
    (lowestLayerPositive : 1 ≤ source.layers.bounds.ellLo)
    (layerCompatible : input.schedule.LayerCompatible source.layers)
    (times_mem : times ∈
      definition73RealAssociatedTimeDomain source.layers tau) :
    (input.targetAuxiliaryTimeParameters tau times lowestLayerPositive
      layerCompatible times_mem).ellMin =
        (source.layers.atomLayer input.currentAtom).1 :=
  rfl

@[simp]
theorem targetAuxiliaryTimeParameters_tMin
    (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.incidence)
    (lowestLayerPositive : 1 ≤ source.layers.bounds.ellLo)
    (layerCompatible : input.schedule.LayerCompatible source.layers)
    (times_mem : times ∈
      definition73RealAssociatedTimeDomain source.layers tau) :
    (input.targetAuxiliaryTimeParameters tau times lowestLayerPositive
      layerCompatible times_mem).tMin = times input.currentAtom :=
  rfl

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
