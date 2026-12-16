module

public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates
public import Boltzmann.HardSphere.Section5ActualTruncatedMarginal
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Original root marginal equals native nonroot-complement integration

Compose the existing physical retained chart, molecule root/nonroot chart,
and original head/tail chart. Their first coordinates are literally the
same physical root variables. Fubini and uniqueness of L1 marginals then
identify the two original integrals, without a supplied coordinate or
operator coherence hypothesis or any normalization of nonroot labels.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

private theorem marked_integral {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    (chart : Z ≃ᵐ X × Y) (preserving : MeasurePreserving chart volume (volume.prod volume))
    (F : Z → ℝ) (inputL1 : Integrable F volume) (S : Set X) (measurable : MeasurableSet S) :
    (∫ x in S, ∫ y, F (chart.symm (x, y))) =
      ∫ z, if (chart z).1 ∈ S then F z else 0 := by
  let marked := (fun z => (chart z).1) ⁻¹' S
  have markedMeasurable : MeasurableSet marked := measurable.preimage (measurable_fst.comp chart.measurable)
  have joint : Integrable (fun point : X × Y => marked.indicator F (chart.symm point)) (volume.prod volume) :=
    (preserving.symm chart).integrable_comp_of_integrable (inputL1.indicator markedMeasurable)
  have pointwise (point : X × Y) : marked.indicator F (chart.symm point) =
      S.indicator (fun x => F (chart.symm (x, point.2))) point.1 := by
    simp only [Set.indicator, marked, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
  have law := (integral_integral (f := fun x y => marked.indicator F (chart.symm (x, y))) joint).trans
    ((preserving.symm chart).integral_comp chart.symm.measurableEmbedding (marked.indicator F))
  simp only [pointwise, integral_integral_indicator _ measurable] at law
  exact law

private theorem ae_marginals {X Y W Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace W] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)] [SigmaFinite (volume : Measure W)]
    (first : Z ≃ᵐ X × Y) (second : Z ≃ᵐ X × W)
    (firstMP : MeasurePreserving first volume (volume.prod volume))
    (secondMP : MeasurePreserving second volume (volume.prod volume))
    (roots : ∀ z, (first z).1 = (second z).1) (F : Z → ℝ) (inputL1 : Integrable F volume) :
    (fun x => ∫ y, F (first.symm (x, y))) =ᵐ[volume]
      (fun x => ∫ w, F (second.symm (x, w))) := by
  have firstL1 := ((firstMP.symm first).integrable_comp_of_integrable inputL1).integral_prod_left
  have secondL1 := ((secondMP.symm second).integrable_comp_of_integrable inputL1).integral_prod_left
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ firstL1 secondL1
  intro S measurable _finite
  dsimp only [Function.comp_def]
  rw [marked_integral first firstMP F inputL1 S measurable, marked_integral second secondMP F inputL1 S measurable]
  simp_rw [roots]

local instance rootMarginalComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

/-- For original full L1 input, the full tail marginal is exactly the
native nonroot integral of its literal complementary marginal, at the
original paper root configuration. All charts are the existing physical
charts; the molecule may occupy any containing sector. -/
theorem ae_actualTailIntegral_eq_nativeNonrootComplement
    {d ell s n : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 (s + n))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (F : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable F volume) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d n, F (actualTailAppend head tail)) =
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          ∫ complement : Definition51ComplementConfiguration d
            (definition510Equation517LabeledMoleculeParticleSubset (s + n) M.molecule),
            F ((canonicalProductCoordinates M bounds d).symm
              (assembleMoleculeConfiguration Identity.equivFin
                (remark513PaperConfigurationToMoleculeRoot M.molecule s roots
                  ((paperConfigurationMeasurableEquiv d s).symm head), nonroot), complement)) := by
  let Root := MoleculeRootConfiguration d M.molecule.data
  let Nonroot := MoleculeNonrootConfiguration d M.molecule.data
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset (s + n) M.molecule)
  letI : MeasureSpace Complement := MeasureSpace.pi
  letI : MeasureSpace Nonroot := MeasureSpace.pi
  letI : MeasureSpace (Nonroot × Complement) := Measure.prod.measureSpace
  haveI : SigmaFinite (volume : Measure Root) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure Nonroot) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  let rootIndex := (remark513RootLineEquivPaperParticleLabel M.molecule s roots).trans (paperParticleLabelEquivFin s)
  let rootChart : Configuration d s ≃ᵐ Root := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.molecule.data.layers => PhasePoint d) rootIndex.symm
  have rootMP : MeasurePreserving rootChart volume volume := volume_measurePreserving_piCongrLeft _ rootIndex.symm
  have rootRead (head : Configuration d s) (line : RootLine M.molecule.data.layers) :
      rootChart head line = head (rootIndex line) := by
    simpa only [Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply rootIndex.symm
        (β := fun _ : RootLine M.molecule.data.layers => PhasePoint d) head (rootIndex line)
  let tailChart := actualTailCoordinates (d := d) (s := s) (n := n)
  let nativeChart := canonicalProductCoordinates M bounds d
  let splitChart := moleculeConfigurationSplitMeasurableEquiv d M.molecule.data Identity.equivFin
  let first := tailChart.symm.trans (rootChart.prodCongr (MeasurableEquiv.refl (Configuration d n)))
  let second := (nativeChart.trans (splitChart.prodCongr (MeasurableEquiv.refl Complement))).trans MeasurableEquiv.prodAssoc
  have firstMP : MeasurePreserving first volume (volume.prod volume) :=
    (rootMP.prod (MeasurePreserving.id _)).comp (actualTailCoordinates_measurePreserving.symm tailChart)
  have secondMP : MeasurePreserving second volume (volume.prod volume) :=
    (measurePreserving_prodAssoc volume volume volume).comp
      (((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.molecule.data Identity.equivFin).prod
        (MeasurePreserving.id _)).comp (canonicalProductCoordinates_measurePreserving M bounds d))
  have sameRoots (point : Definition51FullConfiguration d (s + n)) : (first point).1 = (second point).1 := by
    obtain ⟨⟨head, tail⟩, rfl⟩ := tailChart.surjective point
    change rootChart ((tailChart.symm (tailChart (head, tail))).1) =
      (splitMoleculeConfiguration Identity.equivFin (nativeChart (tailChart (head, tail))).1).1
    rw [tailChart.symm_apply_apply, canonicalProductCoordinates_fst]
    funext line
    rw [rootRead, splitMoleculeConfiguration_root_apply, canonicalPhysicalInput_line, actualTailCoordinates_apply]
    have labelEq : (⟨M.molecule.labels line.1, bounds line.1⟩ : Definition46ParticleLabel (s + n)) =
        (definition46ParticleLabelEquivFin (s + n)).symm (Fin.castAdd n (rootIndex line)) := by
      apply Subtype.ext
      change M.molecule.labels line.1 = M.molecule.labels line.1 - 1 + 1
      have lower := (Finset.mem_Icc.mp (bounds line.1)).1
      omega
    rw [labelEq]
    symm
    change (definition51FullConfigurationEquiv d (s + n)
      ((definition51FullConfigurationEquiv d (s + n)).symm (appendConfiguration head tail)))
        (Fin.castAdd n (rootIndex line)) = _
    rw [Equiv.apply_symm_apply, appendConfiguration_castAdd]
  have equal := ae_marginals first second firstMP secondMP sameRoots F inputL1
  have secondJoint := (secondMP.symm second).integrable_comp_of_integrable inputL1
  filter_upwards [rootMP.quasiMeasurePreserving.ae equal,
    rootMP.quasiMeasurePreserving.ae secondJoint.prod_right_ae] with head same sliceL1
  have rootOriginal : rootChart head = remark513PaperConfigurationToMoleculeRoot M.molecule s roots
      ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    rw [rootRead, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  change Integrable (fun rest : Nonroot × Complement => F (second.symm (rootChart head, rest))) (volume.prod volume) at sliceL1
  have integrated : (∫ rest : Nonroot × Complement, F (second.symm (rootChart head, rest))) =
      ∫ nonroot : Nonroot, ∫ complement : Complement, F (second.symm (rootChart head, (nonroot, complement))) :=
    integral_prod (fun rest : Nonroot × Complement => F (second.symm (rootChart head, rest))) sliceL1
  have combined := same.trans integrated
  change (∫ tail, F (tailChart (rootChart.symm (rootChart head), tail))) =
    ∫ nonroot, ∫ complement, F (nativeChart.symm (splitChart.symm (rootChart head, nonroot), complement)) at combined
  rw [rootChart.symm_apply_apply] at combined
  simpa only [tailChart, nativeChart, splitChart, actualTailCoordinates_apply, moleculeConfigurationSplitMeasurableEquiv_symm_apply, rootOriginal] using combined

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
