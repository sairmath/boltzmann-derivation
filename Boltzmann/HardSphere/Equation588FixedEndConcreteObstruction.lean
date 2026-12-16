module

public import Boltzmann.HardSphere.Equation588FixedEndConcreteParameters
public import Boltzmann.HardSphere.Equation588FixedEndQualifiedCounterexample

/-!
# A fully instantiated structural fixed-end recovery obstruction

The explicit fixed-scale parameter object and its proved numerical window
instantiate the qualified sequence and the all-map ordinary-cut obstruction
together. The existential statement has no numerical-window, candidate-F,
forest, label-kernel, or fixed-end premise.

This concerns only the fixed-scale Lean shell and structural incidence.
It supplies neither a physical trajectory nor a nonzero weighted summand.
In particular it does not refute the weighted equation (5.88), establish
the qualitative hierarchy in Definition 1.6, or prove a counting estimate.

Source: Definition 1.6, pages 13--15; Definitions 3.1--3.3, pages 25--27;
Definition 5.7, pages 40--42; (5.71), page 54; (5.87)--(5.88), pages 57--58;
and the ordinary submolecule rule of Definition 8.1(3), pages 67--68.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A corrected-F candidate with a genuine failed ordinary-cut recovery
exists in the fixed-scale shell, with all numerical conditions discharged.
No nonzero physical or weighted support is asserted. -/
theorem exists_fixedEndQualifiedCandidate_cut_no_rawIso :
    ∃ (parameters : Proposition325Parameters)
      (ell : PositiveCumulantLayerIndex parameters.L)
      (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
        1 < parameters.Lambda piece.1),
      MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
        (fixedEndQualifiedCandidate parameters ell hLambda) ∧
      ∃ piece : PositiveCumulantLayerIndex ell.1,
        ¬ Nonempty (RawIncidenceIso
          ((fixedEndQualifiedCandidate parameters ell hLambda).layerCut
            (equation588CandidatePieceLayer piece)).data.incidence
          (SingleCollisionFixedEnd.singleCollisionFixedBottomMolecule
            piece.1).data.incidence) := by
  obtain ⟨parameters, ell, atLeastTwo, _, hLambda⟩ :=
    exists_fixedEndNumericalWindow
  exact ⟨parameters, ell, hLambda,
    fixedEndQualifiedCandidate_exactF parameters ell hLambda,
    fixedEndQualifiedCandidate_exists_cut_no_rawIso
      parameters ell hLambda atLeastTwo⟩

end

end Boltzmann.HardSphere
