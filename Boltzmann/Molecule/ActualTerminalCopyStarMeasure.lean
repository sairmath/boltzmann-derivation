module

public import Boltzmann.Molecule.ActualTerminalOwnCopyProduct

/-!
# The copy measure on its literal actual terminal STAR coordinates

The index carrier is the actual Sigma of terminal STAR edges whose exact
terminalStarSigmaEquiv decoder is a specified fixed-side original bond of
this root-cut class. A genuine equivalence with that original bond subset
is constructed, not postulated. These actual STARs are proved nonempty
FREE, and each lies in the same native terminal O simple pair as its own
chosen creation event's fixed boundary, by consuming the geometric choice
specification from C1999.

The phase reindexing is a measurable equivalence. Pushing the actual copy
fiber through it gives the independently defined product of residual
Diracs at each actual STAR's own native fixed boundary. No coverage of all
non-owner STARs, owner induction, contact law, or global source identity
is asserted. Root alone compiles and promotes this uncompiled scratch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalCopyStarMeasure

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualCreatedCopyTerminalPair ActualTerminalOwnCopyProduct
open ActualCreatedEventOrigin ActualCutStarVectorSplit ActualClassConditionalMeasure
open ActualCutNativeCopyFactor
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutStarData
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (freeTree : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedTree : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))
  (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)

local notation "tree" => CutTree.cut selection freeTree fixedTree
local notation "B" => BondOnSide data wf selection false edgeClass
local notation "Located" => Sigma (fun terminal : TerminalComponent tree =>
  Definition73StarEdge (MoleculeData.incidence (terminalData tree terminal)))

/-- A literal actual terminal-STAR subset, using exact original label
equality. The original bond may now be a free end; no bond-form filter is
imposed on the terminal carrier. -/
abbrev TerminalCopyStar :=
  {located : Located // ∃ bond : B,
    terminalStarSigmaEquiv tree located =
      originalStarBlockEquiv wf.linePathWellFormed selection
        (Sum.inr ⟨edgeClass, bond.val⟩)}

local notation "S" => TerminalCopyStar data wf selection freeTree fixedTree edgeClass

private theorem original_label_injective : Function.Injective
    (fun bond : B => originalStarBlockEquiv wf.linePathWellFormed selection
      (Sum.inr ⟨edgeClass, bond.val⟩)) := by
  intro first second equal
  apply Subtype.ext
  apply (sigma_mk_injective (β := fun current :
    AffectedOriginalClass wf.linePathWellFormed selection =>
      OriginalBond (canonicalOriginalSegment wf.linePathWellFormed current.val)))
  exact Sum.inr.inj ((originalStarBlockEquiv wf.linePathWellFormed selection).injective equal)

/-- The actual Sigma STAR carrier is exactly the specified original
fixed-side bond subset, with inverse supplied by literal label uniqueness. -/
def bondTerminalStarEquiv : B ≃ S where
  toFun bond :=
    ⟨(terminalStarSigmaEquiv tree).symm
      (originalStarBlockEquiv wf.linePathWellFormed selection
        (Sum.inr ⟨edgeClass, bond.val⟩)),
      ⟨bond, (terminalStarSigmaEquiv tree).apply_symm_apply _⟩⟩
  invFun star := Classical.choose star.property
  left_inv bond := by
    apply original_label_injective data wf selection edgeClass
    have read := Classical.choose_spec
      (show ∃ original : B,
        terminalStarSigmaEquiv tree
          ((terminalStarSigmaEquiv tree).symm
            (originalStarBlockEquiv wf.linePathWellFormed selection
              (Sum.inr ⟨edgeClass, bond.val⟩))) =
          originalStarBlockEquiv wf.linePathWellFormed selection
            (Sum.inr ⟨edgeClass, original.val⟩) from
        ⟨bond, (terminalStarSigmaEquiv tree).apply_symm_apply _⟩)
    exact read.symm.trans ((terminalStarSigmaEquiv tree).apply_symm_apply _)
  right_inv star := by
    apply Subtype.ext
    apply (terminalStarSigmaEquiv tree).injective
    rw [Equiv.apply_symm_apply]
    exact (Classical.choose_spec star.property).symm

private instance terminalCopyStarFintype : Fintype S :=
  Fintype.ofEquiv B (bondTerminalStarEquiv data wf selection freeTree fixedTree edgeClass)

private theorem own_geometry (star : S) :
    ∃ (fixed : Definition73FixedEdge (terminalData tree star.val.1).incidence)
      (atom : (terminalData tree star.val.1).incidence.Atom),
      ownFixedLocation data wf selection freeTree fixedTree edgeClass
          ((bondTerminalStarEquiv data wf selection freeTree fixedTree edgeClass).symm star) =
        ⟨star.val.1, fixed⟩ ∧
      (terminalData tree star.val.1).incidence.atomKind atom = .O ∧
      (terminalData tree star.val.1).incidence.SimplePairAt atom fixed.val star.val.2.val ∧
      (terminalData tree star.val.1).incidence.SameMaximalOvSegment fixed.val star.val.2.val ∧
      (terminalData tree star.val.1).incidence.edgeForm star.val.2.val = .nonemptyEnd .free := by
  let bond := (bondTerminalStarEquiv data wf selection freeTree fixedTree edgeClass).symm star
  have original : terminalStarSigmaEquiv tree star.val =
      originalStarBlockEquiv wf.linePathWellFormed selection
        (Sum.inr ⟨edgeClass, bond.val⟩) := Classical.choose_spec star.property
  obtain ⟨terminal, atom, free, fixed, _freeRoute, fixedRoute, originalRead,
    kind, pair, sameClass, _earlier⟩ := Classical.choose_spec
      (fixed_side_bond_terminal_pair data wf selection freeTree fixedTree edgeClass bond)
  let terminalStar : Definition73StarEdge (terminalData fixedTree terminal).incidence :=
    ⟨free.val, ((terminalData fixedTree terminal).incidence.mem_starEdges _).mpr
      (Or.inr (Or.inl free.property))⟩
  have sameLocation : star.val = (⟨Sum.inr terminal, terminalStar⟩ : Located) :=
    (terminalStarSigmaEquiv tree).injective (original.trans originalRead.symm)
  have ownLocation : ownFixedLocation data wf selection freeTree fixedTree edgeClass bond =
      ⟨Sum.inr terminal, fixed⟩ := fixedRoute
  change ∃ (fixed : Definition73FixedEdge (terminalData tree star.val.1).incidence)
      (atom : (terminalData tree star.val.1).incidence.Atom),
    ownFixedLocation data wf selection freeTree fixedTree edgeClass bond =
      ⟨star.val.1, fixed⟩ ∧ _
  rw [sameLocation]
  exact ⟨fixed, atom, ownLocation, kind, pair, sameClass, free.property⟩

/-- A fixed edge in the SAME actual terminal as this actual STAR.
The definition consumes geometry, rather than merely comparing phases. -/
def nativeFixed (star : S) : Definition73FixedEdge (terminalData tree star.val.1).incidence :=
  Classical.choose (own_geometry data wf selection freeTree fixedTree edgeClass star)

/-- Exact dependent location equality, literal O simple pairing, native
class equality, and now-FREE form for every actual STAR in this subset. -/
theorem nativeFixed_spec (star : S) :
    ∃ atom : (terminalData tree star.val.1).incidence.Atom,
      ownFixedLocation data wf selection freeTree fixedTree edgeClass
          ((bondTerminalStarEquiv data wf selection freeTree fixedTree edgeClass).symm star) =
        ⟨star.val.1, nativeFixed data wf selection freeTree fixedTree edgeClass star⟩ ∧
      (terminalData tree star.val.1).incidence.atomKind atom = .O ∧
      (terminalData tree star.val.1).incidence.SimplePairAt atom
        (nativeFixed data wf selection freeTree fixedTree edgeClass star).val star.val.2.val ∧
      (terminalData tree star.val.1).incidence.SameMaximalOvSegment
        (nativeFixed data wf selection freeTree fixedTree edgeClass star).val star.val.2.val ∧
      (terminalData tree star.val.1).incidence.edgeForm star.val.2.val = .nonemptyEnd .free :=
  Classical.choose_spec (own_geometry data wf selection freeTree fixedTree edgeClass star)

variable (d : ℕ)

/-- Literal reindexing from original fixed-side bonds to the corresponding
actual terminal STARs; both directions are measurable and inverse. -/
def coordinates : (B → PhasePoint d) ≃ᵐ (S → PhasePoint d) :=
  MeasurableEquiv.piCongrLeft (fun _ : S => PhasePoint d)
    (bondTerminalStarEquiv data wf selection freeTree fixedTree edgeClass)

private theorem coordinates_apply (phases : B → PhasePoint d) (star : S) :
    coordinates data wf selection freeTree fixedTree edgeClass d phases star =
      phases ((bondTerminalStarEquiv data wf selection freeTree fixedTree edgeClass).symm star) := by
  obtain ⟨bond, rfl⟩ :=
    (bondTerminalStarEquiv data wf selection freeTree fixedTree edgeClass).surjective star
  unfold coordinates
  rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]

/-- The native vector-copy product indexed by actual terminal STARs.
Each coordinate uses its own fixed edge at that SAME terminal. -/
def nativeCopyProduct
    (fixed : (terminal : TerminalComponent tree) →
      Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence) :
    Measure (S → PhasePoint d) :=
  Measure.pi fun star : S => definition814SerialResidualDirac
    (fixed star.val.1 (nativeFixed data wf selection freeTree fixedTree edgeClass star))

/-- The actual original complement-copy fiber, on its literal terminal
STAR subset, is the independently defined own-native fixed-boundary
product. The proof uses the proved carrier equivalence and Dirac/Pi map,
not an ambient AE assertion, a support argument, or a source-law premise. -/
theorem map_actualFixedCopyFiber_nativeCopyProduct
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :
    Measure.map (coordinates data wf selection freeTree fixedTree edgeClass d)
      (actualFixedCopyFiber data wf selection d edgeClass
        (freePhases data wf selection edgeClass d
          ((terminalMeasurableEquiv freeTree d).symm
            (fun terminal => inputs (Sum.inl terminal))))) =
      nativeCopyProduct data wf selection freeTree fixedTree edgeClass d
        (terminalFixedParameters tree d originalFixed inputs) := by
  rw [actualFixedCopyFiber_eq_terminalOwnCopyProduct data wf selection freeTree fixedTree
    edgeClass d originalFixed inputs]
  unfold terminalOwnCopyProduct nativeCopyProduct
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  rw [ActualCutClassProduct.finitePiDirac, ActualCutClassProduct.finitePiDirac,
    Measure.map_dirac'
      (coordinates data wf selection freeTree fixedTree edgeClass d).measurable]
  apply congrArg Measure.dirac
  funext star
  rw [coordinates_apply]
  obtain ⟨_atom, location, _kind, _pair, _class, _free⟩ :=
    nativeFixed_spec data wf selection freeTree fixedTree edgeClass star
  rw [location]

end

end Boltzmann.Molecule.ActualTerminalCopyStarMeasure
