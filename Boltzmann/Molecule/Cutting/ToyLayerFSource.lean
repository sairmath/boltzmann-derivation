module

public import Boltzmann.Molecule.Cutting.ToyLayerSelectionCompleteFinal
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Exact F representatives supply the Section 11 layer-source inputs

The existing corrected representative predicate is used literally, including
its complete particle-line lifespan carrier. Forests and empty canonical H0
are the displayed Section 11 simplifications, not consequences of F. The
exact source parameter and root labels are reused from Definitions 7.1 and
3.3. No phase-space Good33 assertion is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

variable (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}

/-- The original clause B is a field of the existing exact F predicate. -/
theorem toy_clauseB_of_exactF (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.Definition320ClauseBAt M.wellFormed layer := hF.2.2.2.2.1 layer

/-- The original clause D is a field of the existing exact F predicate. -/
theorem toy_clauseD_of_exactF (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.Definition320ClauseDAt M.wellFormed layer := hF.2.2.2.2.2.2 layer

/-- The physical layer count is the source's ell, using the literal bounds. -/
theorem toy_layerCount_of_exactF (hF : MoleculeData.ExactIsFRepresentative parameters M) :
    M.data.layers.bounds.ellHi + 1 - M.data.layers.bounds.ellLo = parameters.ell := by
  rw [hF.1, hF.2.1]
  omega

/-- All original lines, including possible atom-free lines, occur in a
physical layer in the corrected exact F predicate. B/D and empty H0 then
force each to contain an actual atom. -/
theorem toy_every_line_has_atom_of_exactF
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) :
    ∀ line : M.data.incidence.Line, ∃ atom : M.data.incidence.Atom,
      M.data.incidence.AtomOnLine atom line := by
  intro line
  obtain ⟨layer, ho⟩ := (M.data.layers.allParticleLinesHaveNonemptyLifespan_iff.mp
    hF.allParticleLinesHaveNonemptyLifespan) line
  have hoccurs := (M.data.layers.mem_linesOccurringAt layer line).mpr ho
  rcases (M.toy_clauseB_of_exactF hF layer).1 line hoccurs with ⟨root, _, hconn⟩ | hcross
  · obtain ⟨atom, _, hatom⟩ := hconn.first_intersects
    exact ⟨atom, hatom⟩
  · obtain ⟨_, _, first, _, _, _, _, hpair, hhead⟩ :=
      M.data.toy_crossing_descends_to_distinct_roots M.wellFormed
        (M.toy_clauseD_of_exactF hF) (M.toy_no_initialLink_of_empty hH0)
        Finset.univ (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
        layer (fun _ _ => Finset.subset_univ _) line hcross
    rcases hhead with heq | hconn
    · obtain ⟨atom, _, hatom⟩ := hpair.first_intersects
      exact ⟨atom, heq.symm ▸ hatom⟩
    · obtain ⟨atom, _, hatom⟩ := hconn.first_intersects
      exact ⟨atom, hatom⟩

/-- Section 11.1's absence of empty ends follows from the actual line
coverage and path arity, once the canonical initial-link support is empty. -/
theorem toy_emptyEndEdges_eq_empty_of_exactF
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) : M.data.incidence.emptyEndEdges = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro edge he
  have he' := (M.data.incidence.mem_emptyEndEdges edge).mp he
  have hbottom : M.data.incidence.IsBottomEnd edge := M.data.incidence.emptyEnd_mem_bottomEndEdges he'
  have hkey : (M.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (M.data.incidence.lineOfEdge edge)).1 = edge :=
    congrArg Subtype.val (M.wellFormed.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge
      (⟨edge, hbottom⟩ : M.data.incidence.BottomEnd))
  have hempty := M.data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd
    M.wellFormed.linePathWellFormed (M.data.incidence.lineOfEdge edge) (by rw [hkey]; exact he')
  obtain ⟨atom, hatom⟩ := M.toy_every_line_has_atom_of_exactF hF hH0 (M.data.incidence.lineOfEdge edge)
  have hm := (M.data.incidence.mem_atomsOnLine _ _).mpr hatom
  rw [hempty] at hm
  exact Finset.notMem_empty _ hm

/-- The exact bottom identity now has the original F-family input and
canonical H0 support, with no additional connectivity premise. -/
theorem toy_bottom_connection_eq_of_exactF
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    (previous upper : AtomLayer M.data.layers.bounds) (hprevious : previous.1 + 1 = upper.1) :
    M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper
        M.data.layers.bounds.bottom = M.data.layers.toyCrossingCount previous :=
  M.data.toyConnectionCount_bottom_eq_of_clauses M.wellFormed
    (M.toy_clauseB_of_exactF hF) (M.toy_clauseD_of_exactF hF)
    (M.toy_no_initialLink_of_empty hH0) M.wellFormed.bondOrientation previous upper hprevious

/-- The first actual threshold set is inhabited from exact F bounds and
the source simplifications. The comparison constant retains ell ≤ C. -/
theorem toy_upper_candidates_nonempty_of_exactF
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    {C : ℝ} (hC : 1 ≤ C) (hell : (parameters.ell : ℝ) ≤ C) :
    (ToyLayerSelection.candidates Finset.univ M.data.layers.toyCrossingCount C
      M.definition71Rho).Nonempty :=
  M.toy_upper_candidates_nonempty hH0 hforests (by rw [hF.1]) hC
    (by rw [M.toy_layerCount_of_exactF hF]; exact hell)

/-- The second actual threshold set is inhabited on the already selected
upper carrier. Its full original F/H0 inputs are attached. -/
theorem toy_lower_candidates_nonempty_of_exactF
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    (previous upper : AtomLayer M.data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    {C' : ℝ} (hC' : 1 ≤ C') :
    (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous)).Nonempty :=
  M.toy_lower_candidates_nonempty_from_source hH0
    (M.toy_clauseB_of_exactF hF) (M.toy_clauseD_of_exactF hF) previous upper hprevious hC'

/-- The actual two successive source maxima and all proved structural
conclusions of Proposition 11.24, attached to the existing exact F predicate.
Only the displayed Section 11 simplifications and ordered numerical
inequalities remain explicit. The separate exact paired-bond assertion is
not included in this structural theorem. -/
theorem toy_proposition1124_structure_of_exactF
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) (hfull : M.data.incidence.IsFull)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    {C C' K : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hK : 0 ≤ K)
    (hell : (parameters.ell : ℝ) ≤ C)
    (hroot : C ^ parameters.ell *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho)
    (hfactor : K * C' ^ parameters.ell ≤ C) :
    let hneUpper := M.toy_upper_candidates_nonempty_of_exactF hF hH0 hforests hC hell
    let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
      C M.definition71Rho hneUpper
    let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
      (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
    let hneLower := M.toy_lower_candidates_nonempty_of_exactF hF hH0 previous upper rfl hC'
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous) hneLower
    upper.1 = previous.1 + 1 ∧ lower.1 < upper.1 ∧
    C * M.data.layers.toyCrossingCount upper < C' ^ parameters.ell *
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    M.data.incidence.bondComponentNumber (M.data.layers.toyUpperAtoms lower upper) ≤
      M.data.layers.toyCrossingCount upper ∧
    K * M.data.incidence.bondComponentNumber (M.data.layers.toyUpperAtoms lower upper) <
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    C' * (M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
      (M.data.layers.toyMiddleAtoms lower upper) (M.data.layers.linesCrossingAt previous)).card <
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.atomsAt lower)).IsForest ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.toyUpperAtoms lower upper →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.toyUpperAtoms lower upper) p ≠
        .nonemptyEnd .fixed) ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.atomsAt lower →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.atomsAt lower) p ≠
        .nonemptyEnd .fixed) ∧
    (∀ parent ∈ M.data.layers.atomsAt lower,
      ∀ child ∈ M.data.layers.toyUpperAtoms lower upper, ¬ M.data.incidence.Parent parent child) ∧
    M.data.layers.toySelectedAtoms lower upper =
      M.data.layers.toyUpperAtoms lower upper ∪ M.data.layers.atomsAt lower ∧
    Disjoint (M.data.layers.toyUpperAtoms lower upper) (M.data.layers.atomsAt lower) ∧
    (M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
        (M.data.layers.toyMiddleAtoms lower upper) (M.data.layers.linesCrossingAt previous) = ∅ →
      (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
        (M.data.layers.toyUpperAtoms lower upper)).IsForest) := by
  have hpositive : 1 ≤ M.data.layers.bounds.ellLo := by rw [hF.1]
  have hcount : ((M.data.layers.bounds.ellHi + 1 - M.data.layers.bounds.ellLo : ℕ) : ℝ) ≤ C := by
    rw [M.toy_layerCount_of_exactF hF]
    exact hell
  have hroot' : C ^ M.data.layers.bounds.ellHi *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho := by
    rw [hF.2.1]
    exact hroot
  have hfactor' : K * C' ^ M.data.layers.bounds.ellHi ≤ C := by
    rw [hF.2.1]
    exact hfactor
  have h := M.toy_proposition1124_structure_from_source hH0 hfull
    (M.toy_clauseB_of_exactF hF) (M.toy_clauseD_of_exactF hF)
    hforests hpositive hC hC' hK hcount hroot' hfactor'
  simpa only [hF.2.1] using h

end
end Boltzmann.Molecule.LabeledMolecule
