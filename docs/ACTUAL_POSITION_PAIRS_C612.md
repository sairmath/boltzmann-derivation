# C612: Original O output and incoming/outgoing position-pair gains

Baseline: verified/pushed C611 `a220acabbe5e1461abe943751cbb83005a6c37da`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Full printed pages75--78 and the visual position paragraph after (9.21)
were reread. This follows the original (9.1)/(9.5)/(9.14), not a new model.

## Exact original-source estimates

The legal O second-output position equals the original second-bottom
position on every literal angular input. A measurable cutoff therefore
equals the SAME Q AE under the proved actual retained source; it is not
an equality on arbitrary all-edge states. The exact bottom-position
norm, raw L1 and signed bound transfer without a second coefficient.
The excluded O first-output position is not asserted to give a gain.

For the original incoming position pair {1,2}, the first bottom is proved
equal to its supplied original fixed phase on actual angular inputs.
The same source-AE cutoff reduces the pair to second-bottom proximity
around that actual fixed anchor. All fixed tuple coordinates remain.

For outgoing pair {3,4}, both C and O give the full velocity tube directly.
The actual top-slot readbacks imply

```
abs(t)*norm(v1-v2) <= abs(epsilon)+rho.
```

For C this uses the proved reflected relative-velocity norm, not a
collision law assumed for arbitrary states. The original two speed
bounds hold only on nonzero Q and yield collision flux at most2R.
The zero-offset full velocity tube has the same linear coefficient as
the bottom-position tube. There is no restriction from ambient AE to
a singular source and no measure law inferred from support alone.

All three source estimates retain the exact finite coefficient

```
h = abs(epsilon)+rho, C=ofReal(B)*ofReal(2R),
V=C*sphereMass*volume(ball(0,R)),
A=C*sphereMass*c_d*2^(d-1),
K=V*ofReal(2r)+(1+abs(log r)/log2)*(A*ofReal(4h))
  +A*ofReal(h)*volume(Icc(a,b)).
```

Here 0<r<=1, h<=2r and d>0 remain explicit. The established signed-time
decomposition keeps zero in the near region and negative times through
abs(t). Finite normalized norm and the strictly positive original epsilon
factor prove raw-source L1 before the signed K.toReal bound is used.

## Original-domain logarithmic consumers

The O output, incoming pair and outgoing pair each retain original full
D, ALL-edge position/velocity supports, original measurable Q, fixed
tuple, and arbitrary REAL Cx/Cv. With L=abs(log epsilon)>=1,
rho=r=epsilon^(1-upsilon), h=epsilon+r and R=L^Cv, all three share

```
Klog=sphereMass.toReal*c_d.toReal*
  (4+2^d*(8*(1+1/log2)+2*tau)), p=(d+1)*max(0,Cv).
```

The actual layer interval has exact REAL width tau. The explicit bound
is epsilon^upsilon*B*Klog*L^(p+1); the proved threshold
epsilon<=exp(-max(1,Klog)) gives coefficient one with L^(p+2).
An epsilon-dependent tau needs a uniform bound before fixing this threshold.
No coefficient is doubled and no inverse epsilon is inserted.

The pointwise remaining C position identities additionally prove
norm(x2-x4)=norm(x1-x3) and norm(x2-x3)=norm(x1-x4), with exact radius rho.
Allowed O cross/outgoing norms equal the incoming norm. These identities
are not yet the remaining source consumers; they need actual-source AE
transport. O serial pairs {1,3}/{2,4} remain excluded throughout.

## Verification and residual scope

Seven modules1537lines/13public/1private were promoted by exact import and
status-comment substitutions only; see [freeze](ACTUAL_POSITION_PAIRS_C612_SHA256.txt)
and [transport](ACTUAL_POSITION_PAIRS_C612_TRANSPORT.json). Scratch strict
checks exited0 in20.659s/17.670s/15.774s/15.801s/17.241s/16.552s/16.303s,
with trust0, warnings as errors and no auto-implicit variables. The final
identity source first failed only on a redundant `change` tactic; removing
that one unused line preserved every statement and mathematical step.
Root and independent full-source reviews passed. Public names are
registered exactly once, the private helper excluded, and existing proof
sources unchanged. Production build72.638s and all nine actual-path
strict checks190.353s exited0. Root receipt/compiler/axiom QA passed.
Unchanged final verification remains required before any checkpoint or
push; its actual stable-index receipt will be in the checkpoint message.

These are canonical first-fixed-bottom regular-source gains. Remaining
C serial/cross and O-cross position-source consumers, arbitrary-index
uniform packaging, other fixed orientations, all-free gains, singular
essential-supremum transport, physical acceptance, unrestricted Delta,
native independent cuts and Proposition9.7 remain separate. This is not
Section6 or independent first-eight closure. External Sections3--5/new
BFK/Sections12--15/Fable ownership is unchanged.
