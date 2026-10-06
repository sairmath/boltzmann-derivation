module

public import Boltzmann.Molecule.RootDescentLabels

/-!
# Adjacent one-layer interfaces for equation (5.88)

The paragraph between equations (5.87) and (5.88), printed pages 57--58,
merges the unique top end of each line in `H_k = r(M_k)` with the unique
bottom end of the line carrying the same literal label in `M_{k + 1}`.
This file constructs the exact label-preserving line and restricted-end
equivalences required by that merge.  Labels, line identities, and end-edge
identities remain distinct carriers throughout.

The bullet following equation (5.88) also says that `H_0` is precisely the
set of particles involved in initial links.  The second half of this file
defines that exact literal label finset, proves its canonical line pullback,
and relates label-level Definition 5.14 to the existing line-level predicate.

No quotient of end carriers, bond insertion, incidence pushout, lifespan
gluing, or multi-layer molecule is constructed here.  The equivalences are
the typed interface that any future gluing construction must consume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LineLabeling

/-- Root lines are explicitly equivalent to their literal root labels. -/
noncomputable def rootLineEquivRootLabelSet (M : LabeledMolecule) :
    RootLine M.data.layers ≃
      {label : ℕ // label ∈ M.labels.rootLabelSet M.data.layers} :=
  Equiv.ofBijective
    (fun line =>
      ⟨M.labels line.1,
        (M.labels.mem_rootLabelSet M.data.layers (M.labels line.1)).mpr
          ⟨line.1, line.2, rfl⟩⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      exact M.labels.injective (congrArg Subtype.val heq),
    by
      intro label
      rcases (M.labels.mem_rootLabelSet M.data.layers label.1).mp label.2 with
        ⟨line, hroot, hlabel⟩
      refine ⟨⟨line, hroot⟩, ?_⟩
      apply Subtype.ext
      exact hlabel⟩

@[simp] theorem rootLineEquivRootLabelSet_apply_val
    (M : LabeledMolecule) (line : RootLine M.data.layers) :
    (rootLineEquivRootLabelSet M line).1 = M.labels line.1 :=
  rfl

/-- The unique label-preserving match from the left root lines to the lines
of the right piece carrying one of the interface labels. -/
noncomputable def adjacentInterfaceLineEquiv
    (left right : LabeledMolecule) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet) :
    RootLine left.data.layers ≃
      {line : right.data.incidence.Line //
        line ∈ right.labels.linesLabeledBy H} :=
  (rootLineEquivRootLabelSet left).trans
    ((Equiv.subtypeEquivRight fun label => by rw [hleft]).trans
      (right.labels.linesLabeledByEquiv H hright).symm)

@[simp] theorem adjacentInterfaceLineEquiv_label
    (left right : LabeledMolecule) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (line : RootLine left.data.layers) :
    right.labels
        ((adjacentInterfaceLineEquiv left right H hleft hright line).1) =
      left.labels line.1 := by
  change right.labels
      (((right.labels.linesLabeledByEquiv H hright).symm
        ⟨left.labels line.1, ?_⟩).1) = left.labels line.1
  · exact right.labels.linesLabeledByEquiv_symm_label H hright
      ⟨left.labels line.1, by
        rw [← hleft]
        exact (left.labels.mem_rootLabelSet left.data.layers
          (left.labels line.1)).mpr ⟨line.1, line.2, rfl⟩⟩

@[simp] theorem adjacentInterfaceLineEquiv_symm_label
    (left right : LabeledMolecule) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (line : {line : right.data.incidence.Line //
      line ∈ right.labels.linesLabeledBy H}) :
    left.labels
        (((adjacentInterfaceLineEquiv left right H hleft hright).symm
          line).1) =
      right.labels line.1 := by
  have hforward := adjacentInterfaceLineEquiv_label
    left right H hleft hright
      ((adjacentInterfaceLineEquiv left right H hleft hright).symm line)
  simpa using hforward.symm

end LineLabeling

/-! ## Restricted end carriers for one adjacent interface -/

/-- Top ends of the root lines in the lower one-layer piece. -/
abbrev RootTopEnd (M : LabeledMolecule) :=
  {endEdge : M.data.incidence.TopEnd //
    M.data.layers.IsRootLine
      (M.data.incidence.lineOfEdge endEdge.1)}

/-- Bottom ends whose owning line carries a label in `H`. -/
abbrev LinesLabeledByBottomEnd (M : LabeledMolecule) (H : Finset ℕ) :=
  {endEdge : M.data.incidence.BottomEnd //
    M.data.incidence.lineOfEdge endEdge.1 ∈
      M.labels.linesLabeledBy H}

/-- Restrict Definition 3.6's line/top-end equivalence to root lines. -/
def rootLineEquivRootTopEnd (M : LabeledMolecule) :
    RootLine M.data.layers ≃ RootTopEnd M :=
  Equiv.subtypeEquiv
    M.wellFormed.lineEndWellFormed.lineEquivTopEnd fun line => by
      change M.data.layers.IsRootLine line ↔
        M.data.layers.IsRootLine
          (M.data.incidence.lineOfEdge
            (M.wellFormed.lineEndWellFormed.topEndOf line).1)
      rw [M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf]

/-- Restrict Definition 3.6's line/bottom-end equivalence to the literal
interface-label pullback. -/
def linesLabeledByEquivBottomEnd
    (M : LabeledMolecule) (H : Finset ℕ) :
    {line : M.data.incidence.Line //
      line ∈ M.labels.linesLabeledBy H} ≃
      LinesLabeledByBottomEnd M H :=
  Equiv.subtypeEquiv
    M.wellFormed.lineEndWellFormed.lineEquivBottomEnd fun line => by
      change line ∈ M.labels.linesLabeledBy H ↔
        M.data.incidence.lineOfEdge
            (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 ∈
          M.labels.linesLabeledBy H
      rw [M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]

/-- The exact label-preserving top-end/bottom-end matching used by the
adjacent-piece merge in the paragraph before equation (5.88). -/
def adjacentInterfaceEndEquiv
    (left right : LabeledMolecule) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet) :
    RootTopEnd left ≃ LinesLabeledByBottomEnd right H :=
  (rootLineEquivRootTopEnd left).symm |>.trans
    (LineLabeling.adjacentInterfaceLineEquiv
      left right H hleft hright) |>.trans
      (linesLabeledByEquivBottomEnd right H)

@[simp] theorem adjacentInterfaceEndEquiv_owner
    (left right : LabeledMolecule) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (endEdge : RootTopEnd left) :
    right.data.incidence.lineOfEdge
        ((adjacentInterfaceEndEquiv left right H hleft hright endEdge).1) =
      (LineLabeling.adjacentInterfaceLineEquiv left right H hleft hright
        ⟨left.data.incidence.lineOfEdge endEdge.1, endEdge.2⟩).1 := by
  change right.data.incidence.lineOfEdge
      (right.wellFormed.lineEndWellFormed.bottomEndOf
        (LineLabeling.adjacentInterfaceLineEquiv
          left right H hleft hright
            ⟨left.data.incidence.lineOfEdge endEdge.1, endEdge.2⟩).1).1 = _
  exact right.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _

@[simp] theorem adjacentInterfaceEndEquiv_owner_label
    (left right : LabeledMolecule) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (endEdge : RootTopEnd left) :
    right.labels (right.data.incidence.lineOfEdge
        ((adjacentInterfaceEndEquiv left right H hleft hright endEdge).1)) =
      left.labels (left.data.incidence.lineOfEdge endEdge.1) := by
  rw [adjacentInterfaceEndEquiv_owner]
  exact LineLabeling.adjacentInterfaceLineEquiv_label
    left right H hleft hright
      ⟨left.data.incidence.lineOfEdge endEdge.1, endEdge.2⟩

/-! ## Exact label support of initial links for the paper's `H_0` -/

/-- The existing `linksAtLine` finite carrier is nonempty exactly when the
line is incident to an initial-link identity. -/
@[simp] theorem lineHasInitialLink_iff_linksAtLine_nonempty
    (M : LabeledMolecule) (line : M.data.incidence.Line) :
    M.data.LineHasInitialLink M.wellFormed line ↔
      (M.data.links.linksAtLine
        M.wellFormed.lineEndWellFormed line).Nonempty := by
  constructor
  · rintro ⟨link, hlink⟩
    exact ⟨link, (M.data.links.mem_linksAtLine
      M.wellFormed.lineEndWellFormed line link).mpr hlink⟩
  · rintro ⟨link, hlink⟩
    exact ⟨link, (M.data.links.mem_linksAtLine
      M.wellFormed.lineEndWellFormed line link).mp hlink⟩

/-- Lines which are endpoints of at least one literal initial-link identity. -/
def linesWithInitialLink (M : LabeledMolecule) :
    Finset M.data.incidence.Line := by
  classical
  exact M.data.incidence.lineFinset.filter fun line =>
    M.data.LineHasInitialLink M.wellFormed line

@[simp] theorem mem_linesWithInitialLink
    (M : LabeledMolecule) (line : M.data.incidence.Line) :
    line ∈ linesWithInitialLink M ↔
      M.data.LineHasInitialLink M.wellFormed line := by
  classical
  simp [linesWithInitialLink]

/-- Literal labels of exactly the lines involved in initial links. -/
def initialLinkLabelSet (M : LabeledMolecule) : Finset ℕ :=
  (linesWithInitialLink M).image M.labels

@[simp] theorem mem_initialLinkLabelSet
    (M : LabeledMolecule) (label : ℕ) :
    label ∈ initialLinkLabelSet M ↔
      ∃ line : M.data.incidence.Line,
        M.data.LineHasInitialLink M.wellFormed line ∧
          M.labels line = label := by
  simp [initialLinkLabelSet]

theorem initialLinkLabelSet_subset_labelSet (M : LabeledMolecule) :
    initialLinkLabelSet M ⊆ M.labels.labelSet := by
  intro label hlabel
  rcases (mem_initialLinkLabelSet M label).mp hlabel with
    ⟨line, _hlink, hline⟩
  exact (M.labels.mem_labelSet label).mpr ⟨line, hline⟩

@[simp] theorem linesLabeledBy_initialLinkLabelSet
    (M : LabeledMolecule) :
    M.labels.linesLabeledBy (initialLinkLabelSet M) =
      linesWithInitialLink M := by
  ext line
  constructor
  · intro hline
    rcases (mem_initialLinkLabelSet M (M.labels line)).mp
      ((M.labels.mem_linesLabeledBy (initialLinkLabelSet M) line).mp hline) with
      ⟨linkedLine, hlinked, hlabel⟩
    have : linkedLine = line := M.labels.injective hlabel
    simpa [this] using hlinked
  · intro hline
    apply (M.labels.mem_linesLabeledBy (initialLinkLabelSet M) line).mpr
    exact (mem_initialLinkLabelSet M (M.labels line)).mpr
      ⟨line, (mem_linesWithInitialLink M line).mp hline, rfl⟩

/-- Exact extensional form of the paper's claim that `H_0` is precisely the
labels involved in initial links. -/
theorem initialLinkLabelSet_eq_iff
    (M : LabeledMolecule) (H0 : Finset ℕ) :
    initialLinkLabelSet M = H0 ↔
      ∀ label : ℕ, label ∈ H0 ↔
        ∃ line : M.data.incidence.Line,
          M.data.LineHasInitialLink M.wellFormed line ∧
            M.labels line = label := by
  constructor
  · intro h label
    rw [← h, mem_initialLinkLabelSet]
  · intro h
    ext label
    rw [mem_initialLinkLabelSet]
    exact (h label).symm

/-- At the canonical `H_0`, the label-level Definition 5.14 predicate is
exactly the existing line-level predicate on the initial-link support. -/
theorem definition514RootDescendsIntoLabels_initialLinkLabelSet_iff
    (M : LabeledMolecule) :
    Definition514RootDescendsIntoLabels M (initialLinkLabelSet M) ↔
      Definition514RootDescendsInto M.data (linesWithInitialLink M) := by
  rw [definition514RootDescendsIntoLabels_iff,
    linesLabeledBy_initialLinkLabelSet]
  exact and_iff_right (initialLinkLabelSet_subset_labelSet M)

/-- Substitution form for a displayed `H_0` whose exact initial-link support
equality is supplied by the sequence data. -/
theorem definition514RootDescendsIntoLabels_of_initialLinkLabelSet_eq_iff
    (M : LabeledMolecule) (H0 : Finset ℕ)
    (hH0 : initialLinkLabelSet M = H0) :
    Definition514RootDescendsIntoLabels M H0 ↔
      Definition514RootDescendsInto M.data (linesWithInitialLink M) := by
  rw [← hH0,
    definition514RootDescendsIntoLabels_initialLinkLabelSet_iff]

end

end Boltzmann.Molecule
