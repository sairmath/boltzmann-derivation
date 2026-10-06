module

public import Boltzmann.HardSphere.Definition514MarkedClassFinite
public import Boltzmann.HardSphere.Equation587RegularSequenceTransport

/-!
# Original one-layer class and previous-subset choices in (5.86)--(5.87)

Use the EXISTING Definition-5.11 quotient, choose one representative of
each class, and retain EVERY actual previous-line subset satisfying the
original root-descent condition. The equivalent literal-label carrier is
exactly a class together with Hprev contained in its selected representative.
Changing the representative section gives an actual finite-index bijection
through molecule isomorphisms. No new quotient or unit-fiber claim appears.
The recursive lower class choices, their weight transport and the final
literal forest still have to be connected to this one-layer carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalClassSections
open Classical Boltzmann.Molecule
noncomputable section

private theorem connected_map {source target : RawIncidence} (iso : RawIncidenceIso source target)
    {first second : source.Line}
    (connected : source.LinesConnectedVia source.atomFinset first second) :
    target.LinesConnectedVia target.atomFinset (iso.lineEquiv first) (iso.lineEquiv second) := by
  have mapSame (a b : source.AtomIn source.atomFinset)
      (same : source.SameBondComponentWithin source.atomFinset a b) :
      target.SameBondComponentWithin target.atomFinset
        ⟨iso.atomEquiv a.1, target.mem_atomFinset _⟩
        ⟨iso.atomEquiv b.1, target.mem_atomFinset _⟩ := by
    induction same with
    | rel a b adjacent =>
        exact Relation.EqvGen.rel _ _
          (adjacent.elim (fun h => Or.inl (iso.parent h)) (fun h => Or.inr (iso.parent h)))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ihFirst ihSecond => exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
  rcases connected with ⟨a, b, ha, hb, firstOn, secondOn, same⟩
  exact ⟨iso.atomEquiv a, iso.atomEquiv b, target.mem_atomFinset _, target.mem_atomFinset _,
    iso.atomOnLine firstOn, iso.atomOnLine secondOn, mapSame ⟨a, ha⟩ ⟨b, hb⟩ same⟩

private theorem descends_map {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (selected : Finset source.incidence.Line) (descends : Definition514RootDescendsInto source selected) :
    Definition514RootDescendsInto target (selected.image iso.incidenceIso.lineEquiv) := by
  intro targetRoot targetRootMem
  obtain ⟨root, rfl⟩ := iso.incidenceIso.lineEquiv.surjective targetRoot
  have rootMem : root ∈ source.layers.rootLines :=
    (source.layers.mem_rootLines root).mpr
      ((iso.isRootLine_iff root).mp ((target.layers.mem_rootLines _).mp targetRootMem))
  rcases descends root rootMem with
    ⟨other, otherRoot, distinct, connected⟩ | ⟨line, lineMem, shares⟩
  · refine Or.inl ⟨iso.incidenceIso.lineEquiv other, ?_, ?_, connected_map iso.incidenceIso connected⟩
    · exact (target.layers.mem_rootLines _).mpr
        ((iso.isRootLine_iff other).mpr ((source.layers.mem_rootLines _).mp otherRoot))
    · exact fun equal => distinct (iso.incidenceIso.lineEquiv.injective equal)
  · refine Or.inr ⟨iso.incidenceIso.lineEquiv line, Finset.mem_image.mpr ⟨line, lineMem, rfl⟩, ?_⟩
    exact shares.elim (fun equal => Or.inl (congrArg iso.incidenceIso.lineEquiv equal))
      (fun connected => Or.inr (connected_map iso.incidenceIso connected))

private def selectedEquiv {source target : MoleculeData} (iso : MoleculeDataIso source target) :
    {selected : Finset source.incidence.Line // Definition514RootDescendsInto source selected} ≃
      {selected : Finset target.incidence.Line // Definition514RootDescendsInto target selected} where
  toFun selected := ⟨selected.1.image iso.incidenceIso.lineEquiv, descends_map iso selected.1 selected.2⟩
  invFun selected := ⟨selected.1.image iso.incidenceIso.lineEquiv.symm, descends_map iso.symm selected.1 selected.2⟩
  left_inv selected := by
    apply Subtype.ext
    change (selected.1.image iso.incidenceIso.lineEquiv).image iso.incidenceIso.lineEquiv.symm = selected.1
    simp only [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]
  right_inv selected := by
    apply Subtype.ext
    change (selected.1.image iso.incidenceIso.lineEquiv.symm).image iso.incidenceIso.lineEquiv = selected.1
    simp only [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

/-- A section of the EXISTING quotient map. It chooses one representative
of every original class; it does not impose a new equivalence or condition. -/
structure RepresentativeSection (caps : Definition57Parameters) (layer : ℕ) (roots : Finset ℕ) where
  choose : Definition511FAtRoot caps layer roots → Definition57ExactFAtRoot caps layer roots
  class_choose : ∀ c, definition511FAtRootClass caps layer roots (choose c) = c

/-- A section always exists, using the quotient's original representative. -/
def outSection (caps : Definition57Parameters) (layer : ℕ) (roots : Finset ℕ) :
    RepresentativeSection caps layer roots where
  choose := Quotient.out
  class_choose := Quotient.out_eq

variable {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}

/-- One ORIGINAL Definition-5.11 class and every admissible actual previous
line subset in its chosen representative. Coefficients are not built in. -/
def Choice (selector : RepresentativeSection caps layer roots) :=
  Σ c : Definition511FAtRoot caps layer roots,
    {selected : Finset (selector.choose c).1.data.incidence.Line //
      Definition514RootDescendsInto (selector.choose c).1.data selected}

/-- The literal printed class/Hprev carrier, with its subset and descent
conditions retained together. It uses the same chosen representatives. -/
def LiteralChoice (selector : RepresentativeSection caps layer roots) :=
  Σ c : Definition511FAtRoot caps layer roots,
    {previous : Finset ℕ // Definition514RootDescendsIntoLabels (selector.choose c).1 previous}

private theorem linesOfImage (M : LabeledMolecule) (selected : Finset M.data.incidence.Line) :
    M.labels.linesLabeledBy (selected.image M.labels) = selected := by
  ext line
  rw [M.labels.mem_linesLabeledBy]
  simp only [Finset.mem_image, M.labels.injective.eq_iff, exists_eq_right]

private def selectedLiteralEquiv (M : LabeledMolecule) :
    {selected : Finset M.data.incidence.Line // Definition514RootDescendsInto M.data selected} ≃
      {previous : Finset ℕ // Definition514RootDescendsIntoLabels M previous} where
  toFun selected := ⟨selected.1.image M.labels, by
    constructor
    · intro label belongs
      obtain ⟨line, _selected, rfl⟩ := Finset.mem_image.mp belongs
      exact (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
    · rw [linesOfImage]
      exact selected.2⟩
  invFun previous := ⟨M.labels.linesLabeledBy previous.1, previous.2.2⟩
  left_inv selected := Subtype.ext (linesOfImage M selected.1)
  right_inv previous := Subtype.ext (M.labels.image_linesLabeledBy_of_subset previous.1 previous.2.1)

/-- An exact bijection with the literal class/Hprev index of one recurrence
step. Neither physical subsets nor original classes are identified. -/
def choiceLiteralEquiv (selector : RepresentativeSection caps layer roots) :
    Choice selector ≃ LiteralChoice selector :=
  Equiv.sigmaCongrRight (fun c => selectedLiteralEquiv (selector.choose c).1)

/-- Original class finiteness and the finite actual particle carrier give
finite one-step choices, without a cut/glue enumeration assumption. -/
theorem choice_finite (selector : RepresentativeSection caps layer roots) : Finite (Choice selector) := by
  letI : Finite (Definition511FAtRoot caps layer roots) := definition511FAtRoot_finite
  unfold Choice
  infer_instance

/-- Literal previous-label choices are finite for the same original reason. -/
theorem literalChoice_finite (selector : RepresentativeSection caps layer roots) :
    Finite (LiteralChoice selector) := by
  letI : Finite (Choice selector) := choice_finite selector
  exact Finite.of_equiv _ (choiceLiteralEquiv selector)

/-- Two selected representatives of the same original class have an actual
Definition-3.3 isomorphism. The root labels are preserved, and the previous
subsets must be transported through its line map. -/
def sectionPieceIso (first second : RepresentativeSection caps layer roots)
    (c : Definition511FAtRoot caps layer roots) :
    LabeledMoleculeIso (first.choose c).1 (second.choose c).1 :=
  Classical.choice ((definition511FAtRootClass_eq_iff caps layer roots (first.choose c) (second.choose c)).mp
    ((first.class_choose c).trans (second.class_choose c).symm))

/-- Change selector by retaining EVERY original class and sending its actual
selected lines through an actual complete molecule isomorphism. -/
def choiceEquiv (first second : RepresentativeSection caps layer roots) : Choice first ≃ Choice second :=
  Equiv.sigmaCongrRight (fun c => selectedEquiv (sectionPieceIso first second c).dataIso)

/-- Changing selector leaves the original Definition-5.11 class literally fixed. -/
theorem choiceEquiv_class (first second : RepresentativeSection caps layer roots) (choice : Choice first) :
    (choiceEquiv first second choice).1 = choice.1 := rfl

/-- The selected-line image is actual, not an arbitrary equal-cardinality
choice. Its inverse and the original root-descent condition are proved. -/
theorem choiceEquiv_selected (first second : RepresentativeSection caps layer roots) (choice : Choice first) :
    (choiceEquiv first second choice).2.1 =
      choice.2.1.image (sectionPieceIso first second choice.1).dataIso.incidenceIso.lineEquiv := rfl

/-- The exact corresponding reindexing of the literal class/Hprev carrier.
This does not claim that the numerical Hprev set stays unchanged. -/
def literalChoiceEquiv (first second : RepresentativeSection caps layer roots) :
    LiteralChoice first ≃ LiteralChoice second :=
  (choiceLiteralEquiv first).symm.trans ((choiceEquiv first second).trans (choiceLiteralEquiv second))

end
end Boltzmann.HardSphere.Equation587OriginalClassSections
