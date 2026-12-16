module

public import Boltzmann.Molecule.Definition73CollisionJointReversal

/-!
# Two actual contacts retain their common bond under joint reversal

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the local j=2 dependency in (9.26). The first contact
is C. At EVERY supplied z7, the second contact is its actual reverse C law
or its actual unchanged-time O overlap law, conditioned on the SAME second
bottom phase of the first contact and z7.

Native ordered top-pair volume followed by the true reverse C law for F
and this dependent reverse law for G equals native ordered bottom-pair
volume followed by the original forward C law for F and the SAME G law.
The test retains both signed clocks, the entire bottom/top pair of F and
the entire recovered pair of G. It need not factor and may take infinity.
There is no conditional probability normalization, replacement of the bond
by an independent volume, or supplied kernel/source/measure identity.

The only integration used to build the reversal test is through the
constructed s-finite G kernel at its explicit measurable bond reader.
The established C joint-reversal theorem supplies the equality itself.
Identification with a particular two-atom incidence, its fixed tuple and
actual inverse cut chart remains separate; this is not the complete native
mixed-fixed formula (9.26), a physical Delta law or Proposition 9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoContactDependentJointReversal

open MeasureTheory ProbabilityTheory CollisionJointReversal
open scoped ENNReal

noncomputable section

/-- Concrete dependent two-contact joint reversal. The C reverse output
already carries its original signed time and recovered bottom pair; O uses
the original regular overlap clock without velocity or time reversal. -/
theorem lintegral_twoContact_dependent_joint_reversal
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kindG : AtomKind) (z₇ : PhasePoint d)
    {Q : (ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d))) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let backwardG : Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      match kindG with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ backF, ∫⁻ backG,
        Q ((backF.1, (backF.2, topF)), backG)
          ∂backwardG (backF.2.2, z₇)
          ∂reverseContactKernel d epsilon topF) =
      ∫⁻ bottomF : PhasePoint d × PhasePoint d, ∫⁻ forwardF, ∫⁻ backG,
        Q ((forwardF.1, (bottomF, forwardF.2)), backG)
          ∂backwardG (bottomF.2, z₇)
          ∂definition73RegularContactKernel d .C (epsilon, bottomF) := by
  let backwardG : Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    match kindG with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  letI : IsSFiniteKernel backwardG := by
    cases kindG with
    | C => exact isSFiniteKernel_reverseContactKernel d epsilon
    | O =>
      letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
        isSFiniteKernel_definition73RegularContactKernel d .O
      dsimp only [backwardG]
      infer_instance
  let bond : ℝ × ((PhasePoint d × PhasePoint d) ×
      (PhasePoint d × PhasePoint d)) → PhasePoint d × PhasePoint d :=
    fun joint => (joint.2.1.2, z₇)
  have bond_measurable : Measurable bond := by
    dsimp only [bond]
    exact (measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const
  let actualG := backwardG.comap bond bond_measurable
  let test : ℝ × ((PhasePoint d × PhasePoint d) ×
      (PhasePoint d × PhasePoint d)) → ℝ≥0∞ :=
    fun joint => ∫⁻ backG, Q (joint, backG) ∂backwardG (joint.2.1.2, z₇)
  have test_measurable : Measurable test := by
    exact hQ.lintegral_kernel_prod_right' (κ := actualG)
  exact (lintegral_collisionRegularContact_eq_reverseContactKernel hd he test_measurable).symm

end

end Boltzmann.Molecule.TwoContactDependentJointReversal
