module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedCarrier
public import Boltzmann.Molecule.Cutting.Prop1218StageOne

/-!
# Section 13.5: produced seed statistics on the same Stage 1 output

Source: arXiv:2408.07818v3, printed pages 157--160 and 166--168.
The lower component selection and seed counts below use one current state
throughout.  The extra seeds inject into the atoms of Y; enlarging the induced
ov graph then gives `ovcp(Z) ≤ ovcp(Z0) + |Y|`.  No component-count monotonicity
is assumed: adding atoms is allowed to merge old components.

The carrier of the large branch has exactly Z0 as its degree-three atoms and
every selected ordinary component has at least two such atoms.  Its induced
degree-three ov-component count is therefore exactly the count of Z0.  The
later selected carrier has exactly Z, and replacing Y by its degree-four
part outside Z does not change the union of seeds.  These are the component
statistics used by the source 3COMPDN and SELECT arguments.

Definition 8.4 on printed page 69 has an inconsistent intermediate-vertex
quantifier.  The seed-restricted convention here follows the degree-three
sequences in the proof of Proposition 13.7 (printed page 158) and the
A-valued paths in Lemma 13.9 (printed page 160), rather than claiming a
literal transcription of that earlier quantifier.

The final theorem constructs Stage 1 once and proves the statistics for
every Y in that same output's lower carrier.  It does not assume a second
canonical state, a cutting gain, a numerical certificate, or an all-C
molecule.  The actual general C/O 3COMPDN execution and gain, endpoint-exact
detached-output transport, the producer and bound for weak-degenerate Y,
later stages, and the original complete-cutting obligation remain open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The source increment estimate for the actual current-state seed graphs. -/
theorem proposition1218_stageTwo_ovComponentNumber_Z_le (S L Y : Finset M.Atom) :
    M.proposition1218OvComponentNumber S (M.proposition1218StageTwoZ S L Y) ≤
      M.proposition1218OvComponentNumber S (M.proposition1218StageTwoZ0 S L) +
        Y.card := by
  have inclusion := p1218_stageTwoZ0_subset_Z (M := M) S L Y
  have bound := M.proposition1218_ovComponentNumber_le_add_sdiff_card S inclusion
  exact bound.trans (Nat.add_le_add_left
    (proposition1218_stageTwo_Z_sdiff_Z0_card_le (M := M) S L Y) _)

/-- The large-branch degree-three ov count is the Z0 count in the same
current state; changing the selected ordinary carrier does not change marks. -/
theorem p1218_largeCarrier_ovComponentNumber (S L : Finset M.Atom) :
    M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S
      (M.proposition1218StageTwoLargeCarrier S L)) =
      M.proposition1218OvComponentNumber S (M.proposition1218StageTwoZ0 S L) := by
  rw [p1218_largeCarrier_degreeThree]

/-- The later carrier's degree-three ov count is exactly the Z count. -/
theorem p1218_selectedCarrier_ovComponentNumber {S L Y : Finset M.Atom}
    (hY : Y ⊆ L) :
    M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S
      (M.proposition1218StageTwoSelectedCarrier S L Y)) =
      M.proposition1218OvComponentNumber S (M.proposition1218StageTwoZ S L Y) := by
  rw [p1218_selectedCarrier_degreeThree hY]

/-- A seed-restricted current-state ov path in lower also connects its
endpoints by surviving bonds entirely in lower.  Intermediate serial O atoms
need not be seeds, and are supplied by the no-reverse path lemma. -/
theorem proposition1218_sameOvComponentWithin_lower
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A : Finset M.Atom} (hA : A ⊆ U.lower) {a b : M.AtomIn A}
    (h : M.proposition1218SameOvComponentWithin U.state A a b) :
    M.PostCutSameComponentWithin U.state U.lower
      ⟨a.1, hA a.2⟩ ⟨b.1, hA b.2⟩ := by
  induction h with
  | rel x y adjacent =>
      rcases adjacent with hxy | hyx
      · have member := p1218_lowerComponent_of_ovParentIn hpath hno (hA x.2) hxy
        exact M.postCutSameComponentWithin_symm
          ((p1218_mem_lowerComponent_iff (hA x.2) (hA y.2)).mp member)
      · have member := p1218_lowerComponent_of_ovParentIn hpath hno (hA y.2) hyx
        exact (p1218_mem_lowerComponent_iff (hA y.2) (hA x.2)).mp member
  | refl x => exact M.postCutSameComponentWithin_refl _
  | symm _ _ _ ih => exact M.postCutSameComponentWithin_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact M.postCutSameComponentWithin_trans ih₁ ih₂

/-- The source statistics of the concrete seed sets and selected carriers.
Every set and count in this proposition is defined from U and Y; the theorem
below produces all fields, and none is assumed by the Stage 1 producer. -/
structure proposition1218StageTwoSeedStatistics (M : RawIncidence)
    (U : M.proposition1217UD) (Y : Finset M.Atom) : Prop where
  largeSubset : M.proposition1218StageTwoLargeCarrier U.state U.lower ⊆ U.lower
  largeMarks : M.proposition1218StageTwoDegreeThree U.state
    (M.proposition1218StageTwoLargeCarrier U.state U.lower) =
      M.proposition1218StageTwoZ0 U.state U.lower
  largeComponents : ∀ a ∈ M.proposition1218StageTwoLargeCarrier U.state U.lower,
    2 ≤ (M.proposition1218StageTwoLowerComponent U.state U.lower a ∩
      M.proposition1218StageTwoDegreeThree U.state U.lower).card
  seedSubset : M.proposition1218StageTwoZ U.state U.lower Y ∪ Y ⊆
    M.proposition1218StageTwoSelectedCarrier U.state U.lower Y
  selectedSubset : M.proposition1218StageTwoSelectedCarrier U.state U.lower Y ⊆ U.lower
  selectedMarks : M.proposition1218StageTwoDegreeThree U.state
    (M.proposition1218StageTwoSelectedCarrier U.state U.lower Y) =
      M.proposition1218StageTwoZ U.state U.lower Y
  addedSeeds : (M.proposition1218StageTwoZ U.state U.lower Y \
    M.proposition1218StageTwoZ0 U.state U.lower).card ≤ Y.card
  ovIncrement : M.proposition1218OvComponentNumber U.state
    (M.proposition1218StageTwoZ U.state U.lower Y) ≤
      M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoZ0 U.state U.lower) + Y.card
  fourSeeds : ∀ a ∈ Y \ M.proposition1218StageTwoZ U.state U.lower Y,
    M.degreeIn U.state a = 4
  fourSeedCount : (Y \ M.proposition1218StageTwoZ U.state U.lower Y).card ≤ Y.card
  sameSeedUnion : M.proposition1218StageTwoZ U.state U.lower Y ∪
    (Y \ M.proposition1218StageTwoZ U.state U.lower Y) =
      M.proposition1218StageTwoZ U.state U.lower Y ∪ Y

/-- Canonical lower degree bounds and the finite-set arguments produce the
complete statistical package.  There is no all-C or numerical gain input. -/
theorem proposition1218_stageTwo_seedStatistics
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} (hY : Y ⊆ U.lower) :
    M.proposition1218StageTwoSeedStatistics U Y := by
  classical
  have degree : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a ∧ M.degreeIn U.state a ≤ 4 := by
    intro a ha
    refine ⟨proposition1218_lower_degree_three_le_of_canonical
      hpath hacyclic hreg htop hbottom canonical ha, ?_⟩
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state a
    omega
  exact ⟨p1218_componentHull_subset U.state U.lower _,
    p1218_largeCarrier_degreeThree U.state U.lower,
    fun _ ha => p1218_largeCarrier_component_marks ha,
    (p1218_selectedCarrier_bounds hY).1, (p1218_selectedCarrier_bounds hY).2,
    p1218_selectedCarrier_degreeThree hY,
    proposition1218_stageTwo_Z_sdiff_Z0_card_le U.state U.lower Y,
    proposition1218_stageTwo_ovComponentNumber_Z_le U.state U.lower Y,
    p1218_Y_sdiff_Z_degree_four hY degree,
    Finset.card_le_card (Finset.sdiff_subset), p1218_Y_sdiff_Z_union U.state U.lower Y⟩

/-- One actual Stage 1 run supplies both its original estimates and the
source seed statistics of its own output.  Y is quantified after R,V are
constructed, so the statistics cannot refer to a separately chosen state. -/
theorem proposition1218_stageOne_exists_source_seedStatistics
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      ∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, _, _⟩ :=
    proposition1218_stageOne_exists_source_bound hpath hacyclic hreg htop hbottom hnoTwo
      U red small constants
  exact ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, fun _ hY => proposition1218_stageTwo_seedStatistics
      hpath hacyclic hreg htop hbottom canonical hY⟩

end Boltzmann.Molecule.RawIncidence
