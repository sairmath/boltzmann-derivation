module

public import Boltzmann.Estimates.Section14ReferenceNearTerminal
public import Boltzmann.Estimates.Section14ThreeCausalNearGain
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback

/-!
# The actual recorded near case supplies a causal native gain envelope

The same original tally selects its actual Three before all analytical
parameters. Its near-case geometry selects a current/current or strictly
earlier/current port comparison. The measurable explicit envelope dominates
the SAME original q pointwise and has a genuine uniform native integral gain
at EVERY causal boundary. Its later-variable invariance is proved in the
envelope module, so earlier events remain while later ones are integrated.
No whole-source identity or joint-integral product estimate is assumed.
Consumer: reverse integration of actual reserved gains in (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition
open Section14TerminalWitnessReadback ActualThreeOriginalAtomReadback Section14CausalNearEnvelope
open scoped ENNReal
noncomputable section

/-- The SAME actual near case supplies an explicit causal majorant with native epsilon gain. -/
theorem exists_reference_causal_near_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (index : Fin n) (first second : Section14FreeReference data.incidence (blocks index).steps)
    (notSame : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
      (data.incidence.portEdge second.port))
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    ∃ ref : Section14FreeReference data.incidence (blocks index).steps,
      let terminal := terminalOfOriginalAtom tree ref.creator
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-1) →
              epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
                (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
                Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
                (∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                (∀ state, q state ≠ 0 → ∀ atom,
                  state ∈ (original atom).definition73RegularContactStateSet epsilon) →
                (GoodnessContext.mk epsilon (Function.support q) data.links data.layers).PositionsNear
                  (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) →
                ∃ (selected : target.incidence.Port) (location : NearLocation tree terminal),
                (∀ state, |q state| ≤ envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
                  (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location state) ∧
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
                  (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location
                  (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let bound := epsilon ^ initialLinkUpsilon d *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro tree
  obtain ⟨ref, shape, _nativeRegular, labels, geometry⟩ :=
    section14_reference_near_terminal data wf regular blocks T start record shapes index first second notSame
  refine ⟨ref, ?_⟩
  intro terminal target schedule
  have atomEq (a b : target.incidence.Atom) : a = b := by
    obtain ⟨atom, whole, _degree⟩ := shape
    exact (Finset.mem_singleton.mp (whole ▸ Finset.mem_univ a)).trans
      (Finset.mem_singleton.mp (whole ▸ Finset.mem_univ b)).symm
  obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
    exists_three_causal_near_gain tree terminal shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have fixedPort : target.incidence.portForm Finset.univ port = .nonemptyEnd .fixed :=
    (target.incidence.portForm_univ port).trans ((uniqueFixed port).mpr rfl)
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, gain⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau smallLog small Cx Cv centers q _measurableQ bounded support contacts near
  rcases geometry d epsilon original (Function.support q) contacts near with
    ⟨p, r, pOwner, rOwner, different, nonserial, positions⟩ |
    ⟨p, pOwner, free, nonserial, earlier, before, earlierPort, positions⟩
  · refine ⟨p, Sum.inl r, ?_, ?_⟩
    · apply le_envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
        (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) p (Sum.inl r) q
        (fun state => (bounded state).2)
      · intro state nonzero
        simpa only [originalRead] using support state nonzero
      · intro state nonzero
        have member : state ∈ Function.support q := nonzero
        simpa only [originalRead, comparator] using positions state member
    · intro fixed inputs
      with_reducible
        apply gain tau smallLog small Cx Cv centers p (pOwner.trans (atomEq _ atom)) (Sum.inl r)
          ⟨rOwner.trans (atomEq _ atom), different, ?_⟩ fixed inputs
      intro isO
      exact nonserial ((congrArg target.incidence.atomKind (atomEq _ atom)).trans isO)
  · have different : p ≠ port := fun same => free (same.symm ▸ fixedPort)
    let location : NearLocation tree terminal := Sum.inr ⟨⟨earlier, before⟩, earlierPort⟩
    refine ⟨p, location, ?_, ?_⟩
    · apply le_envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
        (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) p location q
        (fun state => (bounded state).2)
      · intro state nonzero
        simpa only [originalRead] using support state nonzero
      · intro state nonzero
        have member : state ∈ Function.support q := nonzero
        simpa only [originalRead, comparator, location] using positions state member
    · intro fixed inputs
      with_reducible
        apply gain tau smallLog small Cx Cv centers p (pOwner.trans (atomEq _ atom)) location
          ⟨different, ?_⟩ fixed inputs
      intro isO
      with_reducible exact nonserial port (owner.trans (pOwner.trans (atomEq _ atom)).symm) fixedPort ((congrArg target.incidence.atomKind (pOwner.trans (atomEq _ atom))).trans isO)

end
end Boltzmann.Molecule.Section14TerminalTest
