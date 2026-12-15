#!/usr/bin/env python3
"""Assemble Challenge.lean: the verbatim statement closure of Theorem 1.

Ported from the v4.32.1 draft (cc, palomar_draft/verify/assemble_challenge.py)
to the Palomar branch and the module system:

* the output starts with ``module``, ``public import``s of Mathlib, the two
  ``meta import``s needed by the ``run_cmd`` cache resets, the module doc
  (``header.txt``) and ``@[expose] public section``;
* declaration line ranges are read from the built development (``ranges``
  subcommand, which compiles a small non-module script holding one compile
  slot) instead of a file recorded by hand;
* a ``set_option … in`` prefix directly above a copied declaration is copied
  with it.

The code of every supporting declaration is copied verbatim; only docstrings are
replaced (``docs.py``).  The two compared theorems are written separately
(``THEOREMS``), with ``sorry`` proofs.  Usage::

    python3 tools/palomar/challenge/assemble_challenge.py ranges RANGES.txt
    python3 tools/palomar/challenge/assemble_challenge.py assemble RANGES.txt Challenge.lean [--full-mathlib]
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
ROOT = TOOLS.parents[1]
sys.path.insert(0, str(TOOLS))
exec(open(HERE / "docs.py", encoding="utf-8").read())  # defines DOCS  # noqa: S102

# The package options of lakefile.toml that affect elaboration, repeated so that
# the Challenge elaborates the same way when compiled on its own.  The deliberate
# `sorry`s must not become errors, so `warningAsError` is switched off here.
OPTIONS = ["set_option warningAsError false",
           "set_option autoImplicit false",
           "set_option relaxedAutoImplicit false",
           "set_option backward.privateInPublic true",
           "set_option backward.privateInPublic.warn false",
           "set_option backward.isDefEq.respectTransparency false",
           "set_option backward.isDefEq.respectTransparency.types false",
           "set_option backward.isDefEq.respectTransparency.instanceSearchTypes false",
           "set_option synthInstance.maxHeartbeats 40000",
           "set_option synthInstance.maxSize 256"]

RESET = "run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})"
# The order matters.  Among instances of equal priority, instance search tries
# those of later imported modules first, so the import order can change the term
# a declaration elaborates to.  Comparator compares the two theorem statements
# and every declaration they reach with the development, and the copied
# declarations are meant to elaborate exactly as there.  With this order,
# `ContinuousSMul ℝ ℝ` (in `HasDerivWithinAt`) is found as
# `PolynormableSpace.continuousSMul`, and the `PolynormableSpace` instance on
# `Position d` as `LocallyConvexSpace.toPolynormableSpace`, as in the development.
# `Deriv.Basic` imports `LocallyConvex.WithSeminorms` but not `ModuleTopology`;
# without `ModuleTopology` first, `HaarToSphere` brings it in later and the first
# instance becomes `IsModuleTopology.toContinuousSMul`.  Without `AbsConvexOpen`
# the second one is `instPolynormableSpaceOfIsNormableSpace`.
IMPORTS = ["Mathlib.Topology.Algebra.Module.ModuleTopology",
           "Mathlib.Analysis.Calculus.Deriv.Basic",
           "Mathlib.Analysis.LocallyConvex.AbsConvexOpen",
           "Mathlib.Analysis.Normed.Lp.MeasurableSpace",
           "Mathlib.MeasureTheory.Constructions.HaarToSphere",
           "Mathlib.Order.CompletePartialOrder"]
META_IMPORTS = ["Lean.Elab.Command", "Lean.Meta.Tactic.AuxLemma"]

H, K, S, M = "Boltzmann.HardSphere", "Boltzmann.Kinetic", "Boltzmann.Statistical", "Boltzmann.Main"
BLOCKS = [
    ("Boltzmann.Basic.PhaseSpace", "Phase space", ["namespace Boltzmann"],
     ["Position", "Velocity", "PhasePoint", "Configuration", "position", "velocity", "Nonoverlap",
      "nonoverlapSet"], "Boltzmann", ["end Boltzmann"]),
    ("Boltzmann.HardSphere.Collision", "The collision law (1.14)",
     ["namespace Boltzmann.HardSphere", "open scoped InnerProductSpace", "noncomputable section"],
     ["collisionCoefficient", "postVelocity", "postPartnerVelocity"], H, ["end", "end Boltzmann.HardSphere"]),
    ("Boltzmann.HardSphere.Contact", "Contact and the collision map (1.2)",
     ["namespace Boltzmann.HardSphere", "open scoped InnerProductSpace", "noncomputable section"],
     ["ContactAtNormal", "phaseCollisionMap"], H, ["end", "end Boltzmann.HardSphere"]),
    ("Boltzmann.HardSphere.Trajectory", "Particle paths",
     ["namespace Boltzmann.HardSphere", "open Filter", "open scoped NNReal", "noncomputable section"],
     ["RawTrajectory", "trajectoryPosition", "trajectoryVelocity", "VelocityContinuousAt",
      "VelocityLeftContinuousAt", "VelocityDiscontinuousAt", "HasOutgoingPhasePairAt"], H,
     ["end", "end Boltzmann.HardSphere"]),
    ("Boltzmann.HardSphere.OriginalFlow", "Hard-sphere dynamics (Def. 1.1, Prop. 1.2)",
     ["namespace Boltzmann.HardSphere", "open MeasureTheory", "open scoped ENNReal NNReal",
      "noncomputable section"],
     ["originalRegularSet", "OriginalRegularConfiguration", "originalRegularMeasure", "OriginalCollisionAtPair",
      "OriginalCollisionAt", "OriginalParticleCollisionAt", "originalCollisionTimes",
      "originalParticleRealTimePath", "OriginalFreeFlightAt", "OriginalFreeFlightTrajectory",
      "OriginalHardSphereTrajectory", "NoSimultaneousCollisions", "OriginalGlobalCollisionBound",
      "regularFlowTrajectory", "OriginalHardSphereFlowCertificate",
      "OriginalHardSphereFlowCertificate.flowOperator",
      "OriginalHardSphereRegularityInput", "vacuumOriginalHardSphereFlowCertificate",
      "OriginalHardSphereRegularityInput.sectorCollisionBound",
      "OriginalHardSphereRegularityInput.sectorCollisionBound_zero",
      "OriginalHardSphereRegularityInput.sectorCollisionBound_succ",
      "OriginalHardSphereRegularityInput.sectorCertificate"], H, ["end", "end Boltzmann.HardSphere"]),
    ("Boltzmann.Statistical.ConfigurationAppend", "Concatenation of configurations",
     ["namespace Boltzmann.Statistical", "open MeasureTheory"], ["appendConfiguration"], S,
     ["end Boltzmann.Statistical"]),
    ("Boltzmann.Statistical.SymmetricDensity", "Densities on `N`-particle phase space",
     ["namespace Boltzmann.Statistical", "open MeasureTheory", "open scoped ENNReal", "noncomputable section"],
     ["ConfigurationDensity", "productDensity", "nonoverlapIndicator"], S, ["end", "end Boltzmann.Statistical"]),
    ("Boltzmann.Statistical.GrandCanonical", "The initial grand-canonical ensemble (1.6)–(1.8)",
     ["namespace Boltzmann.Statistical", "open MeasureTheory", "open scoped ENNReal NNReal", "noncomputable section"],
     ["OneParticleProbabilityDensity", "instCoeFunOneParticleProbabilityDensityForallPhasePointENNReal",
      "boltzmannGradActivity", "inverseFactorial", "unnormalizedInitialSectorDensity", "partitionSectorTerm",
      "grandCanonicalPartitionFunction", "initialSectorDensity"], S, ["end", "end Boltzmann.Statistical"]),
    ("Boltzmann.Statistical.Correlation", "Correlation functions (1.11)",
     ["namespace Boltzmann.Statistical", "open MeasureTheory", "open scoped ENNReal NNReal", "noncomputable section"],
     ["SectorDensityEvolution", "correlationRescaling", "correlationTailIntegral", "correlationSummand",
      "rescaledCorrelation"], S, ["end", "end Boltzmann.Statistical"]),
    ("Boltzmann.Statistical.CorrelationError", "The `L¹` error of (1.18)",
     ["namespace Boltzmann.Statistical", "open MeasureTheory", "open scoped ENNReal NNReal", "noncomputable section"],
     ["boltzmannProductComparison", "absoluteDifference", "correlationErrorL1"], S,
     ["end", "end Boltzmann.Statistical"]),
    ("Boltzmann.Statistical.FiniteCorrelationError", "The bound (1.18) with finiteness",
     ["namespace Boltzmann.Statistical", "open MeasureTheory", "open scoped ENNReal NNReal", "noncomputable section"],
     ["realCorrelationErrorL1", "FiniteCorrelationErrorBound"], S, ["end", "end Boltzmann.Statistical"]),
    ("Boltzmann.Statistical.HardSphereEvolution", "Evolution of the ensemble (1.9)–(1.10)",
     ["namespace Boltzmann.Statistical", "open MeasureTheory", "open scoped ENNReal NNReal", "noncomputable section"],
     ["restrictToOriginalRegular", "extendFromOriginalRegular", "originalEvolvedRegularSectorDensity",
      "originalEvolvedSectorDensity", "originalGrandCanonicalEvolution"], S, ["end", "end Boltzmann.Statistical"]),
    ("Boltzmann.HardSphere.SphereMeasure", "The sphere of collision normals",
     ["namespace Boltzmann.HardSphere", "open MeasureTheory", "open Set", "open scoped Pointwise",
      "noncomputable section"], ["CollisionNormal", "collisionSphereMeasure"], H, ["end", "end Boltzmann.HardSphere"]),
    ("Boltzmann.Kinetic.CollisionOperator", "The collision operator (1.13)",
     ["namespace Boltzmann.Kinetic", "open MeasureTheory", "open scoped ENNReal InnerProductSpace",
      "noncomputable section"],
     ["collisionKernel", "collisionKernelENNReal", "NonnegativePhaseDensity", "collisionGainIntegrand",
      "collisionLossIntegrand", "collisionGain", "collisionLoss", "CollisionIntegralsFinite", "collisionOperator"],
     K, ["end", "end Boltzmann.Kinetic"]),
    ("Boltzmann.Kinetic.FreeTransport", "Free transport",
     ["namespace Boltzmann.Kinetic", "open MeasureTheory", "open scoped ENNReal", "noncomputable section",
      "variable {d : ℕ}"], ["freeTransport"], K, ["end", "end Boltzmann.Kinetic"]),
    ("Boltzmann.Kinetic.BolNorm", "The norm `Bol_β` (1.15)",
     ["namespace Boltzmann.Kinetic", "open MeasureTheory", "open scoped ENNReal", "noncomputable section",
      "variable {d : ℕ}"], ["latticePosition", "maxwellianWeight", "bolIntegrand", "bolLocalSup", "bolNorm"], K,
     ["end", "end Boltzmann.Kinetic"]),
    ("Boltzmann.Kinetic.MildSolution", "Time-dependent densities",
     ["namespace Boltzmann.Kinetic", "open MeasureTheory", "open scoped ENNReal", "noncomputable section",
      "variable {d : ℕ}"], ["TimeDependentDensity"], K, ["end", "end Boltzmann.Kinetic"]),
    ("Boltzmann.Kinetic.IntervalClassicalSolution", "Solutions of the Boltzmann equation (1.13)",
     ["namespace Boltzmann.Kinetic", "open scoped ENNReal", "noncomputable section", "variable {d : ℕ}"],
     ["paperSolutionTimeInterval", "IntervalClassicalBoltzmannSolution", "FiniteIntervalClassicalBoltzmannSolution"],
     K, ["end", "end Boltzmann.Kinetic"]),
    ("Boltzmann.Statistical.TheoremOneInitialRegularity", "The initial-data assumption (1.17)",
     ["namespace Boltzmann.Statistical", "open MeasureTheory Boltzmann.Kinetic", "open scoped ENNReal",
      "noncomputable section", "variable {d : ℕ}"],
     ["theoremOneInitialRealDensity", "theoremOneInitialSpatialDerivative", "TheoremOneClassicalInitialRegularity"],
     S, ["end", "end Boltzmann.Statistical"]),
    ("Boltzmann.Main.ConcreteModel", "The Maxwellian bound (1.16)",
     ["namespace Boltzmann.Main", "open Boltzmann.Kinetic Boltzmann.Statistical MeasureTheory",
      "open scoped ENNReal", "noncomputable section", "variable {d : ℕ}"],
     ["maxwellianSupBound", "maxwellianEssSupBound"], M, ["end", "end Boltzmann.Main"]),
    ("Boltzmann.Main.StatementCandidate", "The rate (1.34)", ["namespace Boltzmann"], ["paperTheta"], "Boltzmann",
     ["end Boltzmann"]),
    ("Boltzmann.Main.TheoremOneClassicalStatement", "Theorem 1",
     ["namespace Boltzmann.Main",
      "open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.HardSphere MeasureTheory",
      "open scoped ENNReal NNReal", "noncomputable section"],
     ["TheoremOneClassicalConclusionAtRate", "TheoremOneClassicalExplicitRateStatement",
      "TheoremOneClassicalRelativeStatement", "TheoremOneClassicalWithGlobalRegularityStatement"], M,
     ["end", "end Boltzmann.Main"]),
]

THEOREMS = '''/-! ## The compared theorems (proved in `Boltzmann.Main.TheoremOneClassicalHolds`) -/

namespace Boltzmann.Main

/-- **Theorem 1** (Deng–Hani–Ma): equation (1.18) with the explicit exponent (1.34), in every
dimension `d ≥ 2` and for every hard-sphere flow input. -/
theorem theoremOneClassicalExplicitRate (d : ℕ) : TheoremOneClassicalExplicitRateStatement d :=
  sorry

/-- **Theorem 1** in the printed form (some exponent `θ > 0`), together with the existence of a
hard-sphere flow input, so that the explicit-rate theorem does not hold vacuously. -/
theorem theoremOneClassicalWithGlobalRegularity (d : ℕ) :
    TheoremOneClassicalWithGlobalRegularityStatement d :=
  sorry

end Boltzmann.Main
'''

RANGES_SCRIPT = '''{imports}
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  let mods : Array Name := #[{mods}]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "no module {{m}}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if n.isInternal then continue
      match ← findDeclarationRanges? n with
      | some r => IO.println s!"DECL {{m}} {{n}} {{r.range.pos.line}}-{{r.range.endPos.line}}"
      | none => pure ()
'''


def write_ranges(out_path):
    """Compile a throwaway script over the statement modules (`lake env lean`); record DECL ranges."""
    mods = sorted({b[0] for b in BLOCKS})
    script = RANGES_SCRIPT.format(imports="\n".join("import " + m for m in mods),
                                  mods=", ".join("`" + m for m in mods))
    with tempfile.TemporaryDirectory(prefix="palomar-ranges-") as tmp:
        src = Path(tmp) / "Ranges.lean"
        src.write_text(script, encoding="utf-8")
        p = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT, capture_output=True, text=True)
    decls = [l for l in p.stdout.splitlines() if l.startswith("DECL ")]
    if p.returncode != 0 or not decls:
        sys.exit("ranges script failed:\n" + p.stdout[-3000:] + p.stderr[-3000:])
    Path(out_path).write_text("\n".join(decls) + "\n", encoding="utf-8")
    print("%d declaration ranges -> %s" % (len(decls), out_path))


def read_ranges(path):
    ranges = {}
    for line in open(path, encoding="utf-8"):
        if line.startswith("DECL "):
            _, mod, name, rng = line.split()
            a, b = rng.split("-")
            ranges[name] = (mod, int(a), int(b))
    return ranges


def docblock(text):
    return "/-- " + text + " -/"


def strip_doc(lines):
    """Drop a leading docstring from a declaration chunk; return the remaining lines."""
    text = "\n".join(lines)
    if text.lstrip().startswith("/--"):
        end = text.index("-/") + 2
        rest = text[end:]
        if rest.startswith("\n"):
            rest = rest[1:]
        return rest.split("\n")
    return lines


def option_prefix(src, start):
    """`set_option … in` lines directly above a declaration (1-based start line)."""
    out = []
    k = start - 2
    while k >= 0 and src[k].startswith("set_option ") and src[k].rstrip().endswith(" in"):
        out.insert(0, src[k])
        k -= 1
    return out


def ctx_of(header):
    """Context lines of a block, without its `noncomputable section` (one file-wide section)."""
    return [l for l in header if l != "noncomputable section"]


def assemble(ranges_path, out_path, full_mathlib=False):
    ranges = read_ranges(ranges_path)
    out = ["module", ""]
    out += ["public import Mathlib"] if full_mathlib else ["public import " + m for m in IMPORTS]
    out += ["meta import " + m for m in META_IMPORTS] + [""]
    out += open(HERE / "header.txt", encoding="utf-8").read().rstrip("\n").split("\n")
    out += ["", "@[expose] public section", ""] + OPTIONS + ["", "noncomputable section", ""]
    srcs = {}
    used = set()
    open_ctx = None
    open_footer = None
    for k, (mod, title, header, names, ns, footer) in enumerate(BLOCKS):
        src = srcs.setdefault(mod, (ROOT / Path(*mod.split("."))).with_suffix(".lean")
                              .read_text(encoding="utf-8").split("\n"))
        ctx = ctx_of(header)
        if ctx != open_ctx and open_ctx is not None:
            out += [l for l in open_footer if l != "end"]
            out.append("")
        out.append("/-! ## %s (`%s`) -/" % (title, mod))
        if k > 0:
            out.append(RESET)
        if ctx != open_ctx:
            out += ctx
            open_ctx, open_footer = ctx, footer
        out.append("")
        for short in names:
            full_name = ns + "." + short
            m2, a, b = ranges[full_name]
            assert m2 == mod, (full_name, m2, mod)
            code = strip_doc(src[a - 1:b])
            while code and code[-1] == "":
                code.pop()
            out += option_prefix(src, a)
            out.append(docblock(DOCS[full_name]))
            out += code
            out.append("")
            used.add(full_name)
    out += [l for l in open_footer if l != "end"]
    out += ["", "end", ""]
    out += THEOREMS.rstrip("\n").split("\n")
    missing = set(DOCS) - used
    assert not missing, missing
    res = []
    for line in "\n".join(out).split("\n"):
        if line == "" and res and res[-1] == "":
            continue
        res.append(line)
    text = "\n".join(res).rstrip("\n") + "\n"
    Path(out_path).write_text(text, encoding="utf-8")
    long = [(i + 1, len(l)) for i, l in enumerate(res) if len(l) > 100]
    print("%d lines, %d bytes; lines over 100 chars: %s" % (len(res), len(text.encode()), long))


def main():
    if len(sys.argv) >= 3 and sys.argv[1] == "ranges":
        write_ranges(sys.argv[2])
    elif len(sys.argv) >= 4 and sys.argv[1] == "assemble":
        assemble(sys.argv[2], sys.argv[3], "--full-mathlib" in sys.argv)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
