module

public import Boltzmann.Molecule.Definition818ActualTerminalStarOrigin
public import Boltzmann.Molecule.Definition818ActualTerminalStarNonempty
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryCausality

/-!
# Actual terminal fixed parameters have original or earlier nonempty-star origins

Supporting lemmas for the final-component parameter dependence
of Remark 8.17, locked arXiv:2408.07818v3, printed page 74.

Every terminal fixed edge reads either one supplied ORIGINAL fixed edge,
or one actual NONEMPTY star edge of a STRICTLY EARLIER terminal. The edge
witnesses are chosen before dimension, supplied parameters or terminal
inputs. Each new-copy branch uses the existing endpoint-complete actual
free anchor, located in the free subtree by the inverse literal star
equivalence. Its nonempty status follows from its actual original-bond
label and the proved empty-sector equivalence, not a consumer premise.

This is an exact pointwise statement about existing coordinate readers.
It does not classify a specified end's creation history or identify the
singleton-lowest-C anchor with the printed external bottom edge. Star
carriers still retain isolated empty edges; only the resulting earlier
witness is proved nonempty. The general theorem has no all-C, fullness,
orientation, source, measure or independent-boundary premise. The final
corollary uses explicit ROOT fullness to eliminate its inherited-fixed
alternative and expose the earlier bond/free-end form. It does not assert
the general specified-creation-history version of Remark 8.17.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalFixedOrigin

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalStarOrigin ActualTerminalStarNonempty
open ActualTerminalBoundaryCausality ActualComponentProfileDensity
open GeneralCutFreeFixedParameters TerminalFreeFixedEndsAreTop
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutFixedData

noncomputable section

/-- Every actual terminal fixed coordinate has a literal supplied-root
origin or a strictly earlier NONEMPTY actual terminal-star origin,
uniformly over all dimensions and every original-fixed/terminal tuple. -/
theorem terminalFixedParameters_original_or_earlier
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ (terminal : TerminalComponent tree)
      (edge : Definition73FixedEdge (terminalData tree terminal).incidence),
      (∃ original : Definition73FixedEdge data.incidence,
        ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
          (inputs : (part : TerminalComponent tree) →
            Definition73RealAssociatedVariables d (terminalData tree part).incidence),
          terminalFixedParameters tree d originalFixed inputs terminal edge =
            originalFixed original) ∨
      (∃ earlier : TerminalComponent tree,
        terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
        ∃ star : Definition73StarEdge (terminalData tree earlier).incidence,
          (terminalData tree earlier).incidence.edgeForm star.val ≠ .emptyEnd ∧
          ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : (part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            terminalFixedParameters tree d originalFixed inputs terminal edge =
              (inputs earlier).1 star) := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal edge
      left
      refine ⟨fixedEdgeOriginal data wellFormed terminal edge, ?_⟩
      intro d originalFixed inputs
      rfl
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal edge
      cases terminal with
      | inl terminal =>
          rcases ihFree terminal edge with ⟨childOriginal, childRead⟩ |
            ⟨earlier, before, star, nonempty, childRead⟩
          · let wholeEdge : Definition73FixedEdge
                (generalCutData data wellFormed selection).incidence :=
              generalCutOutputFixedEdge data wellFormed selection true childOriginal
            have allocated : GeneralCutEdgeFree data wellFormed selection wholeEdge.val :=
              of_decide_eq_true
                (generalCutOutputEdgeEquiv_allocation data wellFormed selection true
                  childOriginal.val)
            obtain ⟨original, inherited⟩ := generalCut_free_fixed_inherited
              data wellFormed selection wholeEdge.val wholeEdge.property allocated
            have classified : generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection wholeEdge = Sum.inl original := by
              have named :
                  (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                    wellFormed.parentAcyclic selection).symm (Sum.inl original) = wholeEdge := by
                apply Subtype.ext
                exact (generalCutFixedEdgeEquiv_symm_original_val
                  wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
                  original).trans inherited
              simpa only [Equiv.apply_symm_apply] using
                (congrArg (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                  wellFormed.parentAcyclic selection) named).symm
            left
            refine ⟨original, ?_⟩
            intro d originalFixed inputs
            let outer := (terminalMeasurableEquiv free d).symm
              (fun part => inputs (Sum.inl part))
            have freeRead := congrArg
              (fun parameters : Definition73FixedPhaseConfiguration d
                  (generalCutOutputData data wellFormed selection true).incidence =>
                parameters childOriginal)
              (generalCutOutputFixedParameters_anchored_free data wellFormed selection
                d originalFixed outer)
            change terminalFixedParameters free d
                (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
                (fun part => inputs (Sum.inl part)) terminal edge = originalFixed original
            calc
              _ = generalCutFreeFixedParameters data wellFormed selection d
                  originalFixed childOriginal :=
                childRead d
                  (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
                  (fun part => inputs (Sum.inl part))
              _ = generalCutOutputFixedParameters data wellFormed selection d true
                  (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
                  childOriginal := freeRead.symm
              _ = originalFixed original :=
                congrArg (fun label : GeneralCutFixedBlocks wellFormed.linePathWellFormed
                    wellFormed.parentAcyclic selection =>
                  match label with
                  | Sum.inl original => originalFixed original
                  | Sum.inr block => outer.1
                      (generalCutAnchorFreeStar data wellFormed selection block.1)) classified
          · right
            refine ⟨Sum.inl earlier, ?_, star, nonempty, ?_⟩
            · change (terminalEquivFin free earlier).val < (terminalEquivFin free terminal).val
              exact before
            · intro d originalFixed inputs
              exact childRead d
                (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
                (fun part => inputs (Sum.inl part))
      | inr terminal =>
          rcases ihFixed terminal edge with ⟨childOriginal, childRead⟩ |
            ⟨earlier, before, star, nonempty, childRead⟩
          · cases classified : generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection
                (generalCutOutputFixedEdge data wellFormed selection false childOriginal) with
            | inl original =>
                left
                refine ⟨original, ?_⟩
                intro d originalFixed inputs
                let outer := (terminalMeasurableEquiv free d).symm
                  (fun part => inputs (Sum.inl part))
                let boundary := generalCutOutputFixedParameters data wellFormed selection d false
                  (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
                change terminalFixedParameters fixed d boundary
                    (fun part => inputs (Sum.inr part)) terminal edge = originalFixed original
                calc
                  _ = boundary childOriginal :=
                    childRead d boundary (fun part => inputs (Sum.inr part))
                  _ = originalFixed original :=
                    congrArg (fun label : GeneralCutFixedBlocks wellFormed.linePathWellFormed
                        wellFormed.parentAcyclic selection =>
                      match label with
                      | Sum.inl original => originalFixed original
                      | Sum.inr block => outer.1
                          (generalCutAnchorFreeStar data wellFormed selection block.1)) classified
            | inr block =>
                let anchor := generalCutAnchorFreeStar data wellFormed selection block.1
                let located := (terminalStarSigmaEquiv free).symm anchor
                have locatedLabel : terminalStarSigmaEquiv free
                    ⟨located.1, located.2⟩ = anchor :=
                  (terminalStarSigmaEquiv free).apply_symm_apply anchor
                have locatedNonempty :
                    (terminalData free located.1).incidence.edgeForm located.2.val ≠ .emptyEnd := by
                  apply (terminalStarSigmaEquiv_ne_emptyEnd_iff free located.1 located.2).mpr
                  rw [locatedLabel]
                  exact generalCutAnchorFreeStar_ne_emptyEnd data wellFormed selection block.1
                right
                refine ⟨Sum.inl located.1,
                  free_before_fixed selection free fixed located.1 terminal,
                  located.2, locatedNonempty, ?_⟩
                intro d originalFixed inputs
                let outer := (terminalMeasurableEquiv free d).symm
                  (fun part => inputs (Sum.inl part))
                let boundary := generalCutOutputFixedParameters data wellFormed selection d false
                  (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
                change terminalFixedParameters fixed d boundary
                    (fun part => inputs (Sum.inr part)) terminal edge =
                  (inputs (Sum.inl located.1)).1 located.2
                calc
                  _ = boundary childOriginal :=
                    childRead d boundary (fun part => inputs (Sum.inr part))
                  _ = outer.1 anchor :=
                    congrArg (fun label : GeneralCutFixedBlocks wellFormed.linePathWellFormed
                        wellFormed.parentAcyclic selection =>
                      match label with
                      | Sum.inl original => originalFixed original
                      | Sum.inr block => outer.1
                          (generalCutAnchorFreeStar data wellFormed selection block.1)) classified
                  _ = outer.1 (terminalStarSigmaEquiv free ⟨located.1, located.2⟩) :=
                    congrArg (fun originalStar => outer.1 originalStar) locatedLabel.symm
                  _ = (inputs (Sum.inl located.1)).1 located.2 :=
                    terminalMeasurableEquiv_symm_phase free d
                      (fun part => inputs (Sum.inl part)) located.1 located.2
          · right
            refine ⟨Sum.inr earlier, ?_, star, nonempty, ?_⟩
            · change terminalCount free + (terminalEquivFin fixed earlier).val <
                terminalCount free + (terminalEquivFin fixed terminal).val
              exact Nat.add_lt_add_left before _
            · intro d originalFixed inputs
              exact childRead d
                (generalCutOutputFixedParameters data wellFormed selection d false
                  (generalCutAnchoredParameters data wellFormed selection d originalFixed
                    ((terminalMeasurableEquiv free d).symm
                      (fun part => inputs (Sum.inl part)))))
                (fun part => inputs (Sum.inr part))

/-- In the explicit full-root setting of Proposition 8.18, every actual
terminal fixed end reads a bond or free nonempty end of an earlier actual
terminal. This is the full-root coordinate consumer, not a classification
of specified creation histories in nonfull roots or a source-law claim. -/
theorem terminalFixedParameters_earlier_bond_or_free_of_full
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (full : data.incidence.IsFull)
    (terminal : TerminalComponent tree)
    (edge : Definition73FixedEdge (terminalData tree terminal).incidence) :
    ∃ earlier : TerminalComponent tree,
      terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
      ∃ star : Definition73StarEdge (terminalData tree earlier).incidence,
        ((terminalData tree earlier).incidence.edgeForm star.val = .bond ∨
          (terminalData tree earlier).incidence.edgeForm star.val = .nonemptyEnd .free) ∧
        ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
          (inputs : (part : TerminalComponent tree) →
            Definition73RealAssociatedVariables d (terminalData tree part).incidence),
          terminalFixedParameters tree d originalFixed inputs terminal edge =
            (inputs earlier).1 star := by
  rcases terminalFixedParameters_original_or_earlier tree terminal edge with
    ⟨original, _⟩ | ⟨earlier, before, star, nonempty, readback⟩
  · exact False.elim (((data.incidence.isFull_iff_no_fixedEnd).mp full original.val)
      ((data.incidence.mem_fixedEndEdges original.val).mp original.property))
  · refine ⟨earlier, before, star, ?_, readback⟩
    rcases ((terminalData tree earlier).incidence.mem_starEdges star.val).mp star.property with
      bond | free | empty
    · exact Or.inl bond
    · exact Or.inr free
    · exact False.elim (nonempty empty)

end

end Boltzmann.Molecule.ActualTerminalFixedOrigin
