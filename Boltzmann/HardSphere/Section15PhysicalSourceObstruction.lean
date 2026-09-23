import Boltzmann.HardSphere.ConcreteHistoryOracleFirstBandObstruction
import Boltzmann.HardSphere.TruncatedCorrelation

/-!
# Audit: the current global semantic oracle blocks physical (3.20)

Locked source: arXiv:2408.07818v3, Definitions 3.15--3.17, Footnote 6,
Definitions 4.3 and 4.8, and equation (3.20). This audits the CURRENT
implementation and does not assert an inconsistency of the paper.

ConcreteHistoryOracleFirstBandObstruction constructs an admissible
two-particle head-on collision at tau/4, strictly before the query tau/2.
The current closed-band/zero-view convention nevertheless forces the
oracle's view to be zeroLayer. Its global semantic-soundness field is
therefore impossible, independently of the supplied oracle relation.

The implications below use only the ACTUAL existing structure fields.
Every certified context carries the required dimension/diameter/width
positivity; Definition48Parameters itself carries L >= 1. Thus its sector
family includes a positive-layer certified context at particle number two.
No new source hypothesis or axiom is introduced. In particular the current
Definition48GrandCanonicalDynamics, used by definition48ErrorCorrelation,
is uninhabited. A physical equation-(3.20) proof cannot be obtained by
constructing that current input without repairing its internal interface.

These are obstruction/audit results, not Section-15 closure or physical
estimates. They do not concern the independent local prescribed-reduction
and canonical positive-grid constructions, and no contradiction is used
to advertise a physical cutting or error-bound conclusion.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open scoped NNReal

/-- The CURRENT globally semantically certified two-particle context is
empty; its own fields supply all hypotheses of the constructed obstruction. -/
theorem section15_not_nonempty_semanticallyCertified_twoParticles
    (d : ℕ) (epsilon : ℝ) (tau : ℝ≥0) (Lambda Gamma : ℕ) :
    ¬ Nonempty (SemanticallyCertifiedDefinition43TruncationContext
      d 2 epsilon tau Lambda Gamma) := by
  rintro ⟨context⟩
  exact not_definition43ReductionRelationSemanticallySound_twoParticles
    context.dimension_at_least_two context.epsilon_pos context.tau_pos
    context.reductionOracle context.reduction_semantically_sound

/-- A positive layer already occurs in the existing parameter record;
the two-particle sector requires the impossible global certified context. -/
theorem section15_not_nonempty_definition48SectorDynamics_twoParticles
    (d : ℕ) (parameters : Definition48Parameters) :
    ¬ Nonempty (Definition48SectorDynamics d 2 parameters) := by
  rintro ⟨dynamics⟩
  let ell : Definition48PositiveLayerIndex parameters.L :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, parameters.L_positive⟩⟩
  exact section15_not_nonempty_semanticallyCertified_twoParticles d
    parameters.epsilon parameters.tau (parameters.Lambda ell) parameters.Gamma
    ⟨dynamics.truncation ell⟩

/-- The CURRENT grand-canonical input includes sector two, hence is empty.
This establishes an actual internal obstruction to realizing its physical
error, not a permissible external assumption for an error inequality. -/
theorem section15_not_nonempty_definition48GrandCanonicalDynamics
    (d : ℕ) (parameters : Definition48Parameters) :
    ¬ Nonempty (Definition48GrandCanonicalDynamics d parameters) := by
  rintro ⟨dynamics⟩
  exact section15_not_nonempty_definition48SectorDynamics_twoParticles d parameters
    ⟨dynamics.sector 2⟩

end Boltzmann.HardSphere
