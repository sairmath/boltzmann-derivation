# C641: Uniform logarithmic gain from original test support

## Authority and scope

Locked Deng--Hani--Ma v3, Proposition 9.3(1), printed pages 78--79,
the literal alternative (9.22), oriented j=2 source in (9.26), and the
fixed-constant convention on printed page14. Paper SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The full relevant proof, native C/O conventions, original time domain,
fixed endpoint labels and real logarithmic powers were reread.

C640 is verified and actually pushed as `abba1ec1220a0cfd40828e42bbcdd69da2b0f621`,
tree `b2db159b4dc3f4b325900e7d3a4d2decdbe81483`.
Production117.136s/all9strict197.016s and unchanged final119.816s exited0;
all root/independent QA, sairmath safe main FF, ordinary push and readback passed.
Final log `9af99ece73a11ae0b053983c66b4730a8336f0affec81968640b52761904280e`.
Do not repeat those gates.

## Removed proof obligations

If the actual G integral of the SAME original nonnegative Q is nonzero,
one original-support witness gives both the actual free first-bottom speed
and the supplied original G.top1 speed. A nonzero signed nested functional
then selects an actual F state with nonzero inner integral and the native
fixed-bottom readback simultaneously. The free first-bottom speed becomes
the supplied original F.bottom0 speed. No ambient-AE restriction, assumed
fiber integrability or independent endpoint-speed hypothesis is introduced.
Only the Q-weighted functional vanishes outside these endpoint bounds;
this does not assert that the unweighted kernel vanishes there.

For the exact B=1 high-speed, half-axis and small-axis coefficients of C640,
let L=abs(log epsilon), R=L^Cstar, T=max(1,original ellHi)*tau,
kappa=2*max(1,T), q=1+1/log(2), and sigma the native collision sphere mass.
Using the native velocity-ball box bound and L>=1, their sum is at most
Kbox*L^((d+1)*max(0,Cstar)+1), where

    Kbox = sigma.toReal *
      [2^(d+1)*(2*kappa+16*kappa*q+4*tau)
       +4*tau*16^(d-1)+tau*(3+T)*(2*(3+T))^d].

Kbox is independent of epsilon, endpoint tuple, Cstar, upsilon and Q.
Arbitrary real Cstar, including negative values, is retained; no rounding
or unsupported natural/real exponent identification occurs. Native sphere
and velocity volumes are not renormalized.

The final theorem fixes epsilon<=exp(-max(1,Kbox)) before varying the fixed
tuple, Cstar and Q. For original pointwise |Q|<=1 with unchanged all-edge
velocity support, original layer-time domain and (9.22), C640 gives genuine
outer integrability. In the nonzero branch the proved endpoint bounds feed
the numerical coefficient theorem. The existing coefficient absorption
adds one logarithmic power, yielding

    |original epsilon factor * actual nested integral of Q|
      <= epsilon^upsilon * L^((d+1)*max(0,Cstar)+2).

The auxiliary dimension-one invocation is only a numerical absorption step;
it removes an auxiliary inverse power of exponent zero, not the physical
dimension or the original prefactor. The zero-integral branch is direct.
Both C/O kinds, d>=2, 0<upsilon<1/3, literal oriented geometry and original
support remain explicit. No fixed speed, L1, profile-support or source-law
premise is added to the final consumer.

## Exact source map

- [Definition93OrientedActualFixedEndpointSpeed.lean](../Boltzmann/Molecule/Definition93OrientedActualFixedEndpointSpeed.lean): both endpoint speeds from one actual G nonzero support witness.
- [OriginalAlternativeLogCoefficient.lean](../Boltzmann/HardSphere/OriginalAlternativeLogCoefficient.lean): exact three coefficients bounded by uniform Kbox and real log power.
- [Definition93OrientedActualNestedEndpointSpeed.lean](../Boltzmann/Molecule/Definition93OrientedActualNestedEndpointSpeed.lean): both supplied original fixed speeds from a nonzero actual nested functional and native F readback.
- [OrientedActualOriginalLogGain.lean](../Boltzmann/Estimates/OrientedActualOriginalLogGain.lean): genuine L1 and original-normalized coefficient-one logarithmic gain.

## Verification and exact transport

Four modules, 834 lines, four explicit public declarations and one private
helper. All current-hash scratch checks passed the required
`--trust=0 -DwarningAsError=true -DautoImplicit=false` with empty logs:
C99026.850s, C99119.348s, C99217.428s and C99317.321s.
C991's first attempt exited1/23.206s on two local add-le elaborations and
two unused simp arguments; the statement and coefficients were unchanged
by the repair. That failed receipt is retained and is not a successful gate.
Root and independent full-source reviews PASS.
[Freeze](ORIGINAL_SUPPORT_LOG_GAIN_C641_SHA256.txt) and
[transport](ORIGINAL_SUPPORT_LOG_GAIN_C641_TRANSPORT.json) record exact
scratch/production hashes, declarations and successful receipts.
Promotion changes only known imports and the uncompiled-status comment.
Public declarations are registered once, private helper excluded.
Intended index:14paths,4257imports,31071blueprint entries,28919audit commands.
Existing proof sources, dependency pins and verification script are unchanged.

Production63296 completed actual0: build83.022s and all6 actual-path
strict checks141.666s (four sources, umbrella, audit).
Source and umbrella logs are empty. All four new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `6c9d0b1a51e62fe4dc8eac34479c628768f13dc8`.
Completion SHA256: `2969333ff0676e8d924028a9ab5a744f099fb6f9924f203f8108a8ab0fef91ee`.
Results SHA256: `48e7dc843d0e7722a90f4ab2911b476982b9ed74f75cd609da231db4b505cbeb`.
Strict-results SHA256: `db6e030e155458946adec51de99842024354876e567180c6d96ef19f634f65ee`.
Environment SHA256: `2dcdce0558e1808f452f37e76568d271a53bdff4dd78aeffe5e8ca22a6331ad0`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C641 completed full gate, commit or push is claimed yet.

## Remaining paper correspondence

This is a pointwise-in-boundary estimate for the constructed actual nested
regular source with a pointwise unit bound on the original Q. The existing
original ALL-fixed weighted marginal identity permits the next direct
measure-domination step; an every-fixed-fiber equality is not a prerequisite
for a native essential-density bound. Definition7.3 permits a function or
distribution. A fresh formula-level audit confirms that the existing
`tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact` already
gives the common-scale, nonnegative compact unit-mass-profile interpretation
of the literal printed residual/flux product on continuous compact JOINT
tests, including all original fixed ends. The original C position shears,
radius-minus-epsilon residual and negative-part flux are preserved; the
strict-stratum cutoff was already removed. Canonical profiles are constructed.
That particular compact distributional correspondence is not still missing.
Passages to discontinuous/noncompact tests or other regularizations,
the physical prescribed indicator, remaining orientations and other P9.3
cases, full P9.3/P9.7 and Section6 remain open. No independent first-eight
closure, input ambient-AE restriction or arbitrary physical-fiber claim.
Sections3--5/12--15/new BFK/Fable ownership and protected main edit are unchanged.
