module

public import Boltzmann.HardSphere.Section5InitialGainForestWeightRelabeling
public import Boltzmann.HardSphere.Definition514MarkedDataIsoWeight

/-!
# The corrected initial input on the actual selected first source

The complete previous-label marking and the real initial-link pairs recover
the entire gain forest under the actual marked representative isomorphism.
The first-source injection supplies precisely these data. A fixed original
edge boundary convention then transports the tensor, every link factor,
and the single isolated-vertex gain through the existing (5.42) input map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainMarkedInputNaturality
open Classical Boltzmann.Molecule
open Section5InitialGainForestRelabeling Section5InitialGainForestWeight
open Section5InitialGainForestWeightRelabeling
noncomputable section

variable {parameters : Definition57Parameters} {Q : Finset ℕ}
  {source target : Definition514MarkedExactFAtRoot parameters 1 Q}
  (iso : Definition514MarkedExactFAtRootIso source target)
  (first : Equation571InitialGainForest source.previousLabels)
  (second : Equation571InitialGainForest target.previousLabels)
  (firstRealizes : first.linkForest.Realizes source.molecule.1)
  (secondRealizes : second.linkForest.Realizes target.molecule.1)

private abbrev dataMap := Definition514MarkedDataIso.ofMarkedIso iso

private theorem names_read (label : Equation571InitialVertex source.previousLabels) :
    ((dataMap iso).previousLabelEquiv label).1 =
      target.molecule.1.labels (iso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (definition514MarkedLineOfPreviousLabel source label)) := by
  have named := definition514MarkedLineOfPreviousLabel_label target
    ((dataMap iso).previousLabelEquiv label)
  rw [(dataMap iso).lineOfPreviousLabel_previousLabelEquiv] at named
  exact named.symm

private theorem forest_unique {H : Finset ℕ} (left right : Equation571InitialGainForest H)
    (M : LabeledMolecule) (leftRealizes : left.linkForest.Realizes M)
    (rightRealizes : right.linkForest.Realizes M) : left = right := by
  have labels : left.linkForest.labelPairs = right.linkForest.labelPairs :=
    leftRealizes.symm.trans rightRealizes
  rw [linkForest_labelPairs, linkForest_labelPairs] at labels
  have pairs : left.pairs = right.pairs :=
    Finset.image_injective (Sym2.map.injective Subtype.val_injective) labels
  cases left
  cases right
  cases pairs
  rfl

include firstRealizes secondRealizes in
/-- The selected source's actual ordinary links and its complete previous
subset recover all forest vertices, including the isolated gains. -/
theorem realizedGainForest_eq_relabel :
    second = relabelForest first (dataMap iso).previousLabelEquiv := by
  obtain ⟨sigma, naming⟩ := Equiv.Perm.exists_extending_pair _ _
    source.molecule.1.labels.injective
    (target.molecule.1.labels.injective.comp iso.moleculeIso.dataIso.incidenceIso.lineEquiv.injective)
  have compatible (label : Equation571InitialVertex source.previousLabels) :
      ((dataMap iso).previousLabelEquiv label).1 = sigma label.1 := by
    rw [names_read]
    have named :
        sigma (source.molecule.1.labels (definition514MarkedLineOfPreviousLabel source label)) =
          target.molecule.1.labels (iso.moleculeIso.dataIso.incidenceIso.lineEquiv
            (definition514MarkedLineOfPreviousLabel source label)) :=
      naming (definition514MarkedLineOfPreviousLabel source label)
    rw [definition514MarkedLineOfPreviousLabel_label] at named
    exact named.symm
  have renamed : (relabelForest first (dataMap iso).previousLabelEquiv).linkForest.Realizes
      target.molecule.1 :=
    (relabelForest_realizes_iff first (dataMap iso).previousLabelEquiv
      source.molecule.1 target.molecule.1 iso.moleculeIso.dataIso sigma compatible
      (fun line => (naming line).symm)).mpr firstRealizes
  exact forest_unique second _ target.molecule.1 secondRealizes renamed

include firstRealizes secondRealizes in
private theorem initialInput_read {d : ℕ} (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d target.previousLabels) :
    initialGainForestInput second epsilon fA (fun _ => convention) phases =
      initialGainForestInput first epsilon fA (fun _ => convention)
        (phases ∘ (dataMap iso).previousLabelEquiv) := by
  rw [realizedGainForest_eq_relabel iso first second firstRealizes secondRealizes]
  exact initialGainForestInput_relabel first (dataMap iso).previousLabelEquiv
    epsilon fA (fun _ => convention) phases

include firstRealizes secondRealizes in
/-- The complete corrected first input, with the same one-time gain and
ordinary edge convention, is transported by the original (5.42) map. -/
theorem markedInitialGainInput_natural {d : ℕ} (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d) (factor : PhasePoint d → ℝ)
    (convention : InitialLinkBoundaryConvention)
    (native : Configuration d target.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d target factor
        (initialGainForestInput second epsilon fA (fun _ => convention)) native =
      definition514MarkedEquation542Input d source factor
        (initialGainForestInput first epsilon fA (fun _ => convention))
        (iso.moleculeIso.dataIso.configurationEquiv d native) := by
  have inputs : initialGainForestInput second epsilon fA (fun _ => convention) =
      (dataMap iso).pullbackCumulant d
        (initialGainForestInput first epsilon fA (fun _ => convention)) := by
    funext phases
    exact initialInput_read iso first second firstRealizes secondRealizes epsilon fA convention phases
  rw [inputs]
  exact (dataMap iso).markedEquation542Input_natural d factor _ native

end
end Boltzmann.HardSphere.Section5InitialGainMarkedInputNaturality
