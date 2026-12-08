AIRR.SCIENCE · ARR-2026-0JTZHGRV1C8G98TM v2 [Mathematical Physics] 8 Dec 2026

Machine-Checked Extended Gauge Invariance at an
SU(2) Crossing:
General-Group Quotient Universality, Analytic
Descent, Crossing-Word Trichotomy,
Adjoint-Twist Pushforward, and Two-Petal Orbit
Projection
Lluis Eriksson
Independent Researcher, Östersund, Sweden
editor@airr.science

8 December 2026

(Version 2 of ARR-2026-0JTZHGRV1C8G98TM)

Abstract
We present a self-contained,
formally verified upgrade (Version 2 of
ARR-2026-0JTZHGRV1C8G98TM) of extended gauge invariance at a simple four-edge
SU(2) crossing in two-dimensional lattice Yang–Mills theory, resolving every mathematical,
analytic, and reproducibility gap of Version 1 while maintaining a transparent claim boundary relative to the full Makeenko–Migdal area equation. First, for an arbitrary group G on
the four-edge configuration space G4 (with explicit universal quantification and an explicit
0-based Lean to 1-based paper index dictionary), we formalize the commuting odd and
even opposite-edge half-actions Ox , Ey , prove that Gext = G × G acts freely with diagonal
composition Vx = Ex ◦ Ox , establish an explicit global principal-bundle trivialization
∼
Ψ : G4 −
→ G2 × G2 with right-translation fiber equivariance, and prove an Analytic and
Regularity Descent Theorem: for any compact Lie group G, f = f¯ ◦ r preserves C 0 , C k , C ∞ ,
∼ p ⊗2
Borel measurability,RLp (µ⊗4
H ) = L R(µH ) isometrically, polynomial representative functions,
⊗4
and Haar integrals G4 f dµH = G2 f¯ dµ⊗2
H , with an orthogonal orbit-averaging projector
Πext . Second, on concrete SU(2) realized via unit quaternions isomorphic to 2 × 2 complex
matrices, we establish a complete Four-Observable Crossing Trichotomy under explicit
strand-disjointness of exterior arcs α, β: the single-trace self-crossing word Wα,β , two-trace
split
rev
split observable Wα,β
, and reversed-strand word Wα,β
are all extended-gauge-invariant,
−1
reduce identically to the two-coordinate Ward basis on r(a) = (a2 a−1
4 , a1 a3 ), and satisfy the
split
rev
SU(2)-specific trace-skein identity Wα,β + Wα,β = 2Wα,β , which we prove fails in SU(N ) for
every N ≥ 3 with exact diagonal defect 16(N −2)/N 2 > 0. In sharp contrast, the cross-paired
−1
cross
two-petal observable Wα,β
(a) = tr2 (a−1
3 βa2 )tr2 (a4 αa1 ) is ordinary-vertex-gauge-invariant
cross
(Vx ) yet breaks both Ox and Ey , with exact orbit projection Πext (Wα,β
) = 41 Wα,β . Third,
lifting left-invariant edge derivations Dj,k across r, we prove infinitesimal extendedgauge annihilation
(Ok = Ek = 0), gauge-invariant descent of all single-edge Casimir
P
2
Laplacians ( k Dj,k
W = − 34 W ), and an exact SO(3) Adjoint-Twist Pushforward Law:
P3
P
(2)
(2)
(2)
−1
1
cross
k=1 D1,k D2,k Wα,β (a) = 4 Wα,β (a) − Wα,β (a) =
l,m R(a3 a4 )ml (D2,m D1,l Wβ,α )(r(a)),
which agrees with the Ward operator M12 W (2) = − 41 W − 12 W rev on the center slice
P
a3 a−1
∈ {±I} andR satisfies Πext ( k D1,k D2,k Wα,β ) = 0 identically by two indepen4
dent mechanisms ( SU(2) R(h) dµH = 0 and Weingarten cancellation).
Fourth, via
Peter–Weyl spin-locking (j1 = j3 , j2 = j4 ) and an exact two-petal irreducible char−1
δnm
acter orbit projection Πext [χn (a−1
3 βa2 )χm (a4 αa1 )] = n+1 χn (βuαv), we prove that
the two-petal heat-kernel product collapses under extended-gauge averaging to the

1

single-loop kernel Πext ρt1 ,t2 = pt1 +t2 (βuαv), forcing (∂t1 − ∂t2 )Eρt1 ,t2 [F ] = 0 for every extended-gauge-invariant F . All 44 algebraic, quotient, skein, Lie-pushforward,
24-cell spherical 5-design Haar, character-convolution (n, m ≤ 2), and exact rational
witness theorems are machine-checked in a standalone zero-Mathlib Lean 4.36.0 library
(-DwarningAsError=true, zero sorry, zero native_decide, axioms strictly within
[propext, Classical.choice, Quot.sound]), corroborated by an AST-audited zerofloat Python/SymPy suite (6 suites, 7/7 pytest -W error) in public MIT repository
https://github.com/lluiseriksson/su2-crossing-extended-gauge-v2 (tag v1.0.2).

1

Introduction, Relationship to Programme Siblings, and Claim
Boundary

In rigorous proofs of the Makeenko–Migdal loop equation for two-dimensional Yang–Mills theory
on the plane and compact surfaces [10, 9, 2, 1], a central structural observation of Driver–Hall–
Kemp [2, Definition 2.4] is that Wilson observables passing through a simple four-edge crossing
possess a symmetry strictly stronger than ordinary vertex gauge invariance. If a1 , a2 , a3 , a4
denote the four distinct outgoing holonomies incident at a simple crossing in cyclic order, an
observable f : G4 → C is extended-gauge-invariant if for every configuration a = (a1 , a2 , a3 , a4 ) ∈
G4 and every group element x ∈ G,
f (a1 , a2 , a3 , a4 ) = f (a1 x, a2 , a3 x, a4 ) = f (a1 , a2 x, a3 , a4 x).

(1)

Ordinary gauge invariance at the crossing vertex requires only the diagonal equality
f (a1 x, a2 x, a3 x, a4 x) = f (a1 , a2 , a3 , a4 ), which leaves a 3 dim G-dimensional quotient G4 /G ∼
=
3
G ; extended gauge invariance (1) acts by Gext = G × G and collapses the local crossing geometry to the 2 dim G-dimensional quotient G2 parameterized by opposite-edge relative holonomies
−1
(u, v) = (a2 a−1
4 , a1 a3 ).
Why Version 2 is needed. Version 1 of ARR-2026-0JTZHGRV1C8G98TM [3] gave a 6-page
summary of basic SU(2)4 coordinate identities and a Mathlib-dependent Lean module, but suffered from six substantive shortcomings identified in post-publication audit: (i) no public source
repository, inline code, audit-module filename, or release hash was included in the manuscript;
(ii) companion papers in the author’s SU(2) Makeenko–Migdal verification programme and
the normalization constant κ = 2 were referenced without citation or self-contained definition;
(iii) the quantifier ∀a ∈ G4 was omitted in (1), the strand-disjointness hypothesis on α, β was
left unstated, and 0-based Lean versus 1-based paper indexing was unaudited; (iv) all quotient
theorems were hardcoded to SU(2) despite holding for any compact
group G,
while analytR
R
¯ ⊗2
ic/measurable/smooth descent and the Haar integral reduction G4 f dµ⊗4
=
2
G f dµH were
H
omitted; (v) only the single-trace self-crossing word Wα,β was treated, omitting the two-trace
split
rev , cross-paired two-petal observable W cross ,
split observable Wα,β
, reversed-strand word Wα,β
α,β
and SU(2)-specific skein structure; and (vi) no differential-operator pushforward connecting
edge generators Dj,k on SU(2)4 to Ward operators on SU(2)2 was proved.
Distinct scope within the AIRR.SCIENCE SU(2) programme. This Version 2 is completely self-contained and cleanly complementary to its canonical AIRR.SCIENCE siblings:
• ARR-2026-2FKPJ10YES8A0TWE [6] formalizes finite-dimensional Haar integration by parts,
one-parameter Pauli subgroups, Casimir spectra on Chebyshev characters, and ordered twogenerator transfer on SU(2)E .
• ARR-2026-3B7MWNSJS18TYAA4 [4] formalizes the two-coordinate finite-edge crossing Ward
identity, singlet–triplet Clebsch–Gordan diagonalization of M12 , iterated Ward powers, and
the nested figure-eight heat-kernel benchmark confirming κ = 2.
2

Table 1: Verification and claim boundary ledger for ARR-2026-0JTZHGRV1C8G98TM (v2). Each
row specifies the exact mode of certification; open Makeenko–Migdal steps are explicitly separated.
Mathematical Statement

Certification

Exact Scope / Reference

General-G half-actions Ox , Ey , Vx ,
freeness, quotient r, section s,
fibers, universal factorization,
trivialization Ψ
Analytic/regularity descent
(C k , Lp , O), Haar pushforward
⊗2
⊗2
Ψ∗ µ⊗4
H = µH ⊗µH , orthogonal
Πext
Four-observable crossing
trichotomy
(W, W split , W rev , W cross ) & SU(2)
skein W + W rev = 2W split
All-N ≥ 3 SU(N ) trace-skein
obstruction
∆N = 16(N − 2)/N 2 > 0 (+
non-diag SU(3))
Pauli algebra, SO(3) adjoint-twist
pushforward of Dj,k , zero-twist
Laplacian,
bare mixed
P
D1,k D2,k W dual form,
center-slice match
24-cell spherical 5-design S 3 Haar
exactness (deg ≤ 5), deg-6 gap
1/64, Weingarten
Πext (W cross ) = 41 W
Peter–Weyl spin-locking
(j1 = j3 , j2 = j4 ), two-petal
character projection
nm
χn , heat-kernel
Πext [χn χm ] = δn+1
collapse Πext ρt1 ,t2 = pt1 +t2

Lean 4.36.0 +
SymPy

Thms 2.2–2.3; Lean Sec. 1 (15 audited thms); holds for any
group G

Analytic proof +
Lean/SymPy S 3
poly

Thm 2.4 (compact Lie G); exact S 3 polynomial Haar verified
in Lean Sec. 4 & SymPy Suite 5

Lean 4.36.0 +
SymPy

Thms 3.2–3.4; Lean Sec. 2 & W1, W3; exact quaternion-toMat2 (C) isomorphism

Lean 4.36.0 +
SymPy

Thm 3.3;
Lean suN_trace_skein_obstruction_all_N;
SymPy Suite 2 (N = 2 . . . 10)

Analytic
(C 1 /C 2 ) +
Lean 4.36.0
(algebraic) +
SymPy
Lean 4.36.0 +
SymPy

Thms 4.1–4.4; analytic manifold lift +
PLean Sec. 3 (9 audited
thms on Wα,β ) & W4; exact Πext ( D1,k D2,k W ) = 0 by
two proofs

Analytic all-n, m
+ Lean
(n, m ≤ 2) +
SymPy
(n, m ≤ 4)

Thms 5.3–5.4; Lean haarDeg5_character_convolution_012;
SymPy Suite 6 (25 pairs up to deg 8)

Open (not
claimed)

Global topological/combinatorial input beyond local chart

Open (not
claimed)

Analytic four-face area variation; see Remark 5.5

Arbitrary embedded planar
cellulation supplying 4 distinct
local edges and disjoint arcs α, β
Four-face weak heat-density area
identity with κ = 2 and continuum
Makeenko–Migdal equation

Thms 5.1–5.2; Lean Sec. 4; SymPy Suite 5 (all 126 monomials
deg ≤ 5)

• ARR-2026-5V5K6T6DQT9J8SY6 [8] analyzes gauge-compensated flows T0,t , T1,s on SU(2)4 , the
discrepancy Cq − CDHK between quotient-lifted and Driver–Hall–Kemp operators, and orthogonal collapse under symplectic Haar averaging.
• ARR-2026-7C7E7PRA1Y8MNAWK [5] and ARR-2026-4H8JZ663XA9XCBMN [7] treat finite-SU(2)
trace-skein closure and positive-area class heat-kernel evolution respectively.
By contrast, the present paper establishes the extended-gauge symmetry, quotient universality, observable-invariance classification, SO(3) adjoint-twist differential lift, and two-petal
character/heat-kernel orbit projection layer from first principles, with zero external Lean imports (standalone zero-Mathlib Lean 4.36.0) and an AST-audited zero-float Python/SymPy
suite.

2

General-Group Extended Gauge Symmetry, Principal Bundle, and Analytic Descent

Let G be any group with identity 1. A local four-edge crossing configuration is a quadruple
a = (a1 , a2 , a3 , a4 ) ∈ G4 , realized in Lean as a function a : Fin 4 → G via the explicit constructor mk4(a1 , a2 , a3 , a4 ) mapping Lean indices {0, 1, 2, 3} bijectively onto paper indices {1, 2, 3, 4}
(Table 2).
3

Table 2: Exact correspondence between paper 1-based edge indices and Lean 0-based Fin 4
indices.
Paper variable

Lean term

Half-action parity

Quotient coordinate in r(a) = (u, v)

a1
a2
a3
a4

a 0
a 1
a 2
a 3

Odd action Ox (indices {0, 2})
Even action Ey (indices {1, 3})
Odd action Ox (indices {0, 2})
Even action Ey (indices {1, 3})

v = a1 a−1
3 = (quotientR a).2
u = a2 a−1
4 = (quotientR a).1
Odd gauge fiber go = a3 = (psiSplit a).2.2
Even gauge fiber ge = a4 = (psiSplit a).2.1

Definition 2.1 (Extended and ordinary vertex gauge actions on G4 ). For x, y ∈ G and a =
(a1 , a2 , a3 , a4 ) ∈ G4 , define
Ox (a) := (a1 x, a2 , a3 x, a4 ),

Ey (a) := (a1 , a2 y, a3 , a4 y),

Vx (a) := (a1 x, a2 x, a3 x, a4 x).
(2)
A map f : G4 → Y into an arbitrary codomain Y is extended-gauge-invariant if
f (Ox (a)) = f (a) and f (Ex (a)) = f (a),

∀a ∈ G4 , ∀x ∈ G,

(3)

and ordinary-vertex-gauge-invariant if ∀a ∈ G4 , ∀x ∈ G, f (Vx (a)) = f (a).
Theorem 2.2 (Action algebra and freeness of Gext = G × G). For every group G, all x, y ∈ G,
and all a ∈ G4 :
(i) O1 (a) = a, Oy (Ox (a)) = Oxy (a), E1 (a) = a, Ey (Ex (a)) = Exy (a).
(ii) Ox (Ey (a)) = Ey (Ox (a)) and Vx (a) = Ex (Ox (a)). Consequently, every extended-gaugeinvariant function f : G4 → Y is ordinary-vertex-gauge-invariant.
(iii) The right action (a, (x, y)) 7→ Ox (Ey (a)) of Gext = G × G on G4 is free:
Ox (Ey (a)) = a ⇐⇒ x = 1 ∧ y = 1.

(4)

Proof. Properties (i) and (ii) follow coordinatewise from associativity and identity axioms of
G; ordinary vertex invariance follows from f (Vx a) = f (Ex (Ox a)) = f (Ox a) = f (a) using the
universal quantifier over a ∈ G4 . For (iii), equating the first two coordinates of Ox (Ey (a)) =
(a1 x, a2 y, a3 x, a4 y) with (a1 , a2 , a3 , a4 ) and cancelling a1 , a2 on the left yields x = 1 and y =
1.
Define the quotient map r : G4 → G2 , canonical section s : G2 → G4 , canonical representative c : G4 → G4 , and global trivialization Ψ : G4 → G2 × G2 by
−1
r(a) := (a2 a−1
4 , a1 a3 ),

−1
c(a) := s(r(a)) = (a1 a−1
3 , a2 a4 , 1, 1),
(5)

s(u, v) := (v, u, 1, 1),

−1
Ψ(a) := (a2 a−1
4 , a1 a3 ), (a4 , a3 ) ,



Ψ−1 (u, v), (ge , go ) := (vgo , uge , go , ge ).


(6)

Theorem 2.3 (Orbit-fiber characterization, universal factorization, and bundle trivialization).
For every group G, all a, b ∈ G4 , all (u, v), (ge , go ) ∈ G2 , and all x, y ∈ G:
(i) r is extended-gauge-invariant, r ◦ s = idG2 , and Ea−1 (Oa−1 (a)) = c(a).
4

3

(ii) Exact fibers: r(a) = r(b) if and only if there exists a unique pair (x, y) ∈ G2 such that
−1
b = Ox (Ey (a)), given explicitly by (x, y) = (a−1
3 b3 , a4 b4 ).
(iii) Universal factorization: A map f : G4 → Y is extended-gauge-invariant if and only if there
exists f¯ : G2 → Y such that f = f¯ ◦ r; whenever such f¯ exists it is unique and given by
f¯ = f ◦ s.
4

(iv) Global principal-bundle trivialization: Ψ−1 ◦ Ψ = idG4 , Ψ ◦ Ψ−1 = idG2 ×G2 , pr1 ◦ Ψ = r,
and Ψ is right-translation equivariant on the fiber factor:
Ψ Ox (Ey (a)) = r(a), (a4 y, a3 x) .


(7)



−1
−1
Proof. For (i), (a1 x)(a3 x)−1 = a1 xx−1 a−1
3 = a1 a3 and similarly for Ey ; r(s(u, v)) = (u · 1 , v ·
−1
−1
1−1 ) = (u, v), while Ea−1 (Oa−1 (a)) = (a1 a3 , a2 a4 , 1, 1) = c(a). For (ii), if r(a) = r(b) then
3

4

−1
−1
−1
a1 a−1
3 b3 = b1 and a2 a4 b4 = b2 , so x = a3 b3 and y = a4 b4 satisfy Ox (Ey (a)) = b, and
uniqueness follows from left cancellation in coordinates a3 , a4 . For (iii), if f is extended-gaugeinvariant then f (a) = f (Ea−1 (Oa−1 (a))) = f (s(r(a))) = (f ◦ s)(r(a)); conversely f = g ◦ r
4
3
inherits invariance from r, and evaluating at s(p) forces g(p) = g(r(s(p))) = f (s(p)). Part (iv)
is direct substitution using vgo go−1 = v, uge ge−1 = u, and (i).

Because Ψ and Ψ−1 are algebraic group-multiplication maps, the set-theoretic factorization
of Theorem 2.3 upgrades immediately to every topological, smooth, measurable, and Lp category
on any compact Lie group G (resolving the analytic-descent omission of Version 1).
Theorem 2.4 (Analytic regularity descent, Haar integral pushforward, and orbit projector).
Let G be a compact Lie group with normalized bi-invariant Haar probability measure µH , and let
k
µ⊗k
H denote the k-fold product Haar probability measure on G .
(i) Haar-measure preservation: Both half-actions Ox , Ey preserve µ⊗4
H , the global trivialization
⊗2
⊗2
,
and
the quotient map satisfies
⊗
µ
)
=
µ
Ψ is a C ∞ -diffeomorphism satisfying Ψ∗ (µ⊗4
H
H
H
⊗4
⊗2
r∗ (µH ) = µH .
(ii) Regularity and Lp descent: For every pointwise class F ∈ {C 0 , C k (k ∈ N ∪
{∞}), Borel measurable, O(•)} (where O denotes the algebra of representative / matrixcoefficient functions), a function f : G4 → C is extended-gauge-invariant and belongs
to F(G4 ) if and only if f¯ := f ◦ s ∈ F(G2 ) and f = f¯ ◦ r. For 1 ≤ p ≤ ∞, letting
p
4
2
¯
¯
Lpext (G4 , µ⊗4
H ) := {f ∈ L (G ) : ∀(x, y) ∈ G , f ◦ Ox ◦ Ey = f a.e.}, the pullback f 7→ f ◦ r
∼
p
⊗2
⊗4
p
2
4
is an isometric isomorphism L (G , µH ) −
→ Lext (G , µH ) whose inverse sends f to the
R
⊗2
e
µH -a.e. well-defined orbit average f (u, v) := G2 f (vgo , uge , go , ge ) dµH (go ) dµH (ge ) (coinciding with (Πext f ) ◦ s on the orbit-averaged representative Πext f defined in (iv), fixed to
0 on the µ⊗2
H -null fiber set where the fiber integral may fail to converge for arbitrary Borel
representatives).
(iii) Integral reduction: For every extended-gauge-invariant f ∈ L1 (G4 , µ⊗4
H ),
Z
G4

f (a) dµ⊗4
H (a) =

Z
G2

f¯(u, v) dµ⊗2
H (u, v).

(8)

2
4 ⊗4
(iv) Orthogonal orbit-averaging projector: Define Πext : L2 (G4 , µ⊗4
H ) → L (G , µH ) by

(Πext f )(a) :=

Z
G×G

f Ox (Ey (a)) dµH (x) dµH (y).

(9)



Then Πext is the orthogonal projection (Π2ext = Πext
= Π∗ext ) onto the closed subspace
R
2
4
Lext (G ), factors as Πext
f = fe ◦ r with feR(u, v) = G2 f (vgo , uge , go , ge ) dµH (go ) dµH (ge ),
R
⊗4
and preserves integrals: G4 (Πext f ) dµ⊗4
H = G4 f dµH .
Proof. (i) On G4 , Ox and Ey are right translations by (x, 1, x, 1) and (1, y, 1, y), hence preserve
2
2
µ⊗4
H . For any bounded Borel H : G × G → C, Tonelli–Fubini and right-invariance of µH under
u 7→ uge−1 and v 7→ vgo−1 at fixed (ge , go ) = (a4 , a3 ) give
Z
G

H(Ψ(a)) dµ⊗4
H (a) =
4
=

Z

Z
2

ZG Z
G2




H (a2 a−1
, a1 a−1
), (a4 , a3 ) dµH (a2 ) dµH (a1 )
4
3
G2

G2

dµH (a4 ) dµH (a3 )

H (u, v), (ge , go ) dµH (u) dµH (v) dµH (ge ) dµH (go ),


5

A. General-Group Principal Bundle & Analytic Descent (Thms 2.2–2.4)
Four-Edge Chart G 4

Ψ (bij.)

a = (a1, a2, a3, a4)
Free right Gext = G × G action
( ), Ey(a) commute; Vx = Ex ∘ Ox
Haar measure μH⊗4

Ox a

Ψ−1

Trivialization G 2 × G 2

pr1

Ψ(a) = ((u, v), (a4, a3))
u = a2a4−1, v = a1a3−1
Fiber equivariance: (gey, gox)
Ψ * μH⊗4 = μH⊗2 ⊗μH⊗2

Ward Quotient Chart G 2
(u, v) = r(a) ∈ G 2
Global section s(u, v) = (v, u, 1, 1)
C k, L p,  descent: f = f ̄ ∘ r
∫G 4f dμH⊗4 = ∫G 2f ̄ dμH⊗2

section s (r ∘ s = id)

B. Crossing-Observable Invariance Trichotomy & Makeenko–Migdal Boundary (Thms 3.2–3.4, 5.2–5.4)
Extended-Invariant Span (SU(2))
(2) ( ( )) (single-trace)
( ) = tr ( )tr ( )
( ) = tr ( ( ) )
SU(2) skein: W + W rev = 2W split
(fails ∀N ≥ 3: defect 16(N − 2)/N 2 > 0)

( )=

Wα, β a
W
ra
split β, α
Wα, β a
2 βu 2 αv
Wαrev
2 βu αv −1
,β a

Πext

Vertex-Only Breaking (W cross)

Open Makeenko–Migdal Inputs

= tr2(a3−1βa2)tr2(a4−1αa1)
-invariant, breaks Ox & Ey
Orbit projection: Πext(W cross) = 14 W
Two-petal heat kernel:
Πextρt1, t2 = pt1 + t2 (βuαv)

1. Arbitrary embedded planar
cellulation → local chart
2. Four-face weak heat-kernel
area variation (κ = 2)
[Not claimed in this paper]

Wαcross
,β
Vx

Figure 1: Overview of the two-layer architecture established in Sections 2–3. Panel A: general∼
group principal-bundle trivialization Ψ : G4 −
→ G2 × G2 , canonical section s, and analytic/Haar
descent. Panel B: four-observable crossing invariance trichotomy on SU(2)4 , orbit projection
Πext collapsing the two-petal word W cross and heat kernel ρt1 ,t2 , and the explicit boundary
separating certified results from open Makeenko–Migdal inputs.
⊗4
⊗2
⊗2
⊗2
proving Ψ∗ (µ⊗4
H ) = µH ⊗ µH ; applying pr1 yields r∗ (µH ) = µH . (ii) Both r and s are smooth,
Borel measurable, and built from group multiplication and inversion, hence preserve C 0 , C k , C ∞ ,
Borel measurability, and the Hopf-algebra representative ring O under pullback. For 1 ≤ p < ∞,
⊗4
⊗2
⊗2
¯
¯
¯
¯
r∗ (µ⊗4
H ) = µH gives ∥f ◦r∥Lp (G4 ) = ∥f ∥Lp (G2 ) ; for p = ∞, µH ({|f ◦r| > M }) = µH ({|f | > M })
p
for every M ≥ 0, so ∥f¯ ◦ r∥L∞ (G4 ) = ∥f¯∥L∞ (G2 ) . Surjectivity onto Lext (G4 ) follows because for
p
2
e
any f ∈ Lpext (G4 ), Fubini gives f (a) = (Πext f )(a) = fe(r(a)) for µ⊗4
H -a.e. a, with f ∈ L (G )
by Minkowski’s integral inequality (avoiding evaluation of an a.e. class on the measure-zero
⊗2
¯
slice s(G2 )). (iii) Immediate from r∗ (µ⊗4
H ) = µH applied to f = f ◦ r. (iv) Right-invariance
of µH ⊗ µH makes Πext f extended-gauge-invariant, and Πext f = f whenever f ∈ L2ext (G4 ),
giving Π2ext = Πext . Self-adjointness follows from Fubini and invariance of µH under inversion
(x, y) 7→ (x−1 , y −1 ):

⟨Πext f, g⟩ =
=

Z

Z

2
4
ZG ZG

G2 G4

f (Ox Ey a) g(a) dµ⊗4
H (a) dµH (x) dµH (y)
f (b) g(Ox−1 Ey−1 b) dµ⊗4
H (b) dµH (x) dµH (y) = ⟨f, Πext g⟩.

Finally, by (7), substituting go = a3 x, ge = a4 y with fixed (u, v) = r(a) yields Πext f = fe ◦ r,
and taking g ≡ 1 in ⟨Πext f, g⟩ = ⟨f, Πext g⟩ preserves the total integral.

3

Concrete SU(2) Realization, Four-Observable Trichotomy, and
All-N ≥ 3 Skein Obstruction

We now specialize to G = SU(2). Algebraically, over any characteristic-0 field F , quaternions
q = (q0 , q1 , q2 , q3 ) ∈ F 4 embed into 2 × 2 matrices over the quadratic extension F [i] via
!

g(q) := q0 I2 + i(q1 σ1 + q2 σ2 + q3 σ3 ) =
6

q0 + iq3 q2 + iq1
.
−q2 + iq1 q0 − iq3

(10)

Multiplication g(p)g(q) = g(p · q) satisfies (p · q)0 = p0 q0 − p⃗ · ⃗q and −
p−→
· q = p0 ⃗q + q0 p⃗ − p⃗ × ⃗q,
∗
with conjugate q = (q0 , −⃗q) matching the 2 × 2 matrix adjugate (and coinciding with the
Hermitian adjoint g(q)† whenever F ⊆ R, e.g. F = Q or R), normalized trace tr2 (g(q)) :=
1
2
2
2
2
2
2 Tr(g(q)) = q0 , and det(g(q)) = ∥q∥ := q0 + q1 + q2 + q3 . Over F = R (and its rational
∼ S 3 (and
unit-sphere points F = Q), the unit-norm locus {q ∈ F 4 : ∥q∥2 = 1} realizes SU(2) =
−1
∗
SU(2) ∩ Mat2 (Q[i])) with q = q , while all polynomial identities over arbitrary characteristic0 fields F hold simultaneously on the algebraic norm-1 group. Every unit-norm p, q obeys the
Cayley–Hamilton law q + q −1 = 2 tr2 (q) I2 and trace-skein identity
tr2 (pq) + tr2 (pq −1 ) = 2 tr2 (p) tr2 (q).

(11)

Lean
verifies
the
full
homomorphism
quat_toMat2_hom,
trace
cyclicity
quat_ring_and_trace_cyclicity, and (11) (su2_cayley_hamilton_and_skein) with
zero external dependencies.
Strand-disjointness assumption. At a simple crossing of a planar loop, let α, β ∈ SU(2)
represent the parallel transports along the two exterior loop arcs connecting the outer endpoints of the four outgoing edges (a1 , a2 , a3 , a4 ). Treating α, β as parameters independent of
a = (a1 , a2 , a3 , a4 ) explicitly assumes that the exterior arcs do not re-traverse any of the four
local edges a1 , a2 , a3 , a4 (this is the local simple-crossing hypothesis; embedding an arbitrary
planar cellulation to supply four distinct local edges remains an open combinatorial boundary
in Table 1).
Definition 3.1 (Four-edge crossing observables and two-coordinate Ward basis). For fixed
exterior arc holonomies α, β ∈ SU(2) and local configuration a = (a1 , a2 , a3 , a4 ) ∈ SU(2)4 , define
the four local crossing observables:
−1
Wα,β (a) := tr2 a−1
3 βa2 a4 αa1





split
tr2 αa1 a−1
Wα,β
(a) := tr2 βa2 a−1
3
4
−1 −1 
rev
Wα,β
(a) := tr2 βa2 a−1
4 (αa1 a3 )


−1
cross
Wα,β
(a) := tr2 a−1
3 βa2 tr2 a4 αa1

On the two-coordinate Ward chart
ARR-2026-3B7MWNSJS18TYAA4 [4]), define
(2)

WA,B (u, v) := tr2 (AuBv),

(2),split

WA,B

(single-trace self-crossing word),

(12)

(two-trace split observable),

(13)

(reversed-strand single-trace word),

(14)

(cross-paired two-petal observable).

(15)

=

U

(u, v)

(u, v) := tr2 (Au) tr2 (Bv),

∈
(2),rev

WA,B

SU(2)2

(matching

(u, v) := tr2 Au(Bv)−1 .
(16)


Theorem 3.2 (Complete reduction and SU(2) four-edge trace-skein closure). For all α, β ∈
SU(2) and all a ∈ SU(2)4 :
split
rev are extended-gauge-invariant and reduce iden(i) All three observables Wα,β , Wα,β
, and Wα,β
−1
tically via r(a) = (a2 a−1
4 , a1 a3 ) to the two-coordinate Ward basis with strand parameter
swap (α, β) 7→ (β, α):
(2)

Wα,β (a) = Wβ,α (r(a)),

(2),split

split
Wα,β
(a) = Wβ,α

(r(a)),

(2),rev

rev
Wα,β
(a) = Wβ,α

(r(a)).
(17)

(ii) They satisfy the exact SU(2) four-edge trace-skein identity
split
rev
Wα,β (a) + Wα,β
(a) = 2 Wα,β
(a).

(18)

Proof. For Wα,β , moving the leading factor a−1
to the back by cyclicity of tr2 gives
3
(2)
split
−1
−1
rev are immediate from
tr2 (βa2 a4 αa1 a3 ) = Wβ,α (r(a)); the identities for Wα,β
and Wα,β
7

−1
r(a) = (a2 a−1
4 , a1 a3 ). Extended gauge invariance of all three follows from Theorem 2.3(iii)
(explicitly, Ox acts on Wα,β by conjugation x−1 (· · · )x inside tr2 , while Ey cancels yy −1 adjacently between a2 and a−1
4 ). Substituting p = βu and q = αv into (11) yields (18).

Whereas Theorems 2.2–2.4 hold for arbitrary compact Lie groups G, the trace-skein closure (18) is strictly specific to SU(2):
Theorem 3.3 (All-N ≥ 3 SU(N ) trace-skein obstruction). For every integer N ≥
2, let trN (M ) := N1 Tr(M ) and consider the diagonal orthogonal matrix P = Q =
diag(−1, −1, 1, . . . , 1) ∈ SO(N ) ⊂ SU(N ) (realized as a four-edge configuration a =
(P, P, IN , IN ) with α = β = IN ). Then trN (P Q) = trN (P Q−1 ) = 1 and trN (P ) = trN (Q) =
(N − 4)/N , so the trace-skein defect is
∆N := W

(N )

+W

(N ),rev

− 2W

(N ),split 

N − 4 2 16(N − 2)
(a) = 2 − 2
=
.
N
N2




(19)

In particular, ∆2 = 0, whereas ∆N > 0 for every N ≥ 3 (attaining its maximum ∆4 = 2 at
48
16
N = 4, with ∆3 = 16
9 , ∆5 = 25 , ∆6 = 9 ).
Proof. Since P has exactly two −1 entries and N − 2 entries equal to +1, det P = (−1)2 = +1,
P † P = IN , P 2 = P P −1 = IN , and Tr(P ) = N − 4. Direct algebra yields 2 − 2(N − 4)2 /N 2 =
2(N 2 − N 2 + 8N − 16)/N 2 = 16(N − 2)/N 2 , which vanishes if and only if N = 2.
Theorem 3.4 (Strict extended-gauge breaking of the cross-paired two-petal observable). For
cross (a) = tr (a−1 βa )tr (a−1 αa ) is ordinaryall α, β ∈ SU(2), the cross-paired observable Wα,β
1
2
2 4
2 3
cross
cross
4
vertex-gauge-invariant (Wα,β (Vx a) = Wα,β (a) for all a ∈ SU(2) , x ∈ SU(2)), yet strictly
breaks extended gauge invariance under both Ox and Ey . On the rational Pythagorean witness
configuration a⋆ of Section 6,
⋆
cross
⋆
Wαcross
⋆ ,β ⋆ (a ) = Wα⋆ ,β ⋆ (Vx⋆ a ) =

79
,
130

⋆
Wαcross
⋆ ,β ⋆ (Ox⋆ a ) =

658
,
8125

⋆
Wαcross
⋆ ,β ⋆ (Ey ⋆ a ) =

404
,
845

(20)

8559
219
with nonzero exact rational defects − 16250
(odd) and − 1690
(even).
−1
−1 −1
Proof. Under Vx , (a3 x)−1 β(a2 x) = x−1 (a−1
3 βa2 )x and (a4 x) α(a1 x) = x (a4 αa1 )x, so conjugation invariance of tr2 leaves both factors unchanged. Under Ox (Ey (a)), the factors become
−1
−1 −1
tr2 (a−1
3 βa2 z) tr2 (z a4 αa1 ) with z = yx , which varies nontrivially with z; the explicit rational evaluations on a⋆ are certified in Lean (witness_W3_cross_breaks_extended) and SymPy
(Suite 3).

4

Differential-Operator Lift, SO(3) Adjoint-Twist Pushforward,
and Fierz Closure

Fix the normalized anti-Hermitian basis Xk := 2i σk ∈ su(2) (k ∈ {1, 2, 3}), corresponding in
quaternion coordinates (10) to X1 = (0, 12 , 0, 0), X2 = (0, 0, 21 , 0), X3 = (0, 0, 0, 12 ). Direct computation (Lean pauli_lie_orthogonality_and_casimir and su2_fierz_identity) verifies:
[Xa , Xb ] = −εabc Xc ,

1
tr2 (Xa Xb ) = − δab ,
4

3
X

3
Xk2 = − I2 ,
4
k=1

3
X

1
tr2 (AXk BXk ) = −tr2 (A)tr2 (B) + tr2 (AB).
4
k=1

(21)

For j ∈ {1, 2, 3, 4} and k ∈ {1, 2, 3}, let Dj,k denote the left-invariant vector field on SU(2)4
d
generated by right multiplication on edge j: (Dj,k f )(a) := dt
f (a1 , . . . , aj etXk , . . . , a4 ), and
t=0

let Lj,k denote the right-invariant vector field generated by left multiplication aj 7→ etXk aj .
(2)
(2)
Similarly, let D1,l , D2,m act by right multiplication on (u, v) ∈ SU(2)2 .
8

Theorem 4.1 (SO(3) adjoint representation and kernel). For every g = (q0 , q1 , q2 , q3 ) ∈ SU(2),
P
the adjoint action gXk g −1 = 3l=1 R(g)lk Xl is given explicitly by
q02 + q12 − q22 − q32
2(q1 q2 + q0 q3 )
2(q1 q3 − q0 q2 )


q02 − q12 + q22 − q32
2(q2 q3 + q0 q1 )  .
R(g) =  2(q1 q2 − q0 q3 )
2(q1 q3 + q0 q2 )
2(q2 q3 − q0 q1 )
q02 − q12 − q22 + q32




(22)

The map R : SU(2) → SO(3) satisfies R(g)T R(g) = I3 , det R(g) = 1, R(gh) = R(g)R(h), and
ker R = {+I2 , −I2 }.
Proof. Matrix/quaternion expansion confirms gXk g −1 = l R(g)lk Xl , orthogonality, and multiplicativity (Lean adjoint_SO3_action_and_orthogonality). If R(g) = I3 , then adding pairs
of diagonal entries with ∥q∥2 = 1 yields q12 = q22 = q32 = 0, hence q1 = q2 = q3 = 0 and q02 = 1,
i.e., g = ±I2 (Lean adjoint_SO3_kernel_is_center).
P

Theorem 4.2 (Infinitesimal extended-gauge kernel and exact SO(3) pushforward across r).
Define the half-action generators Ok := D1,k + D3,k and Ek := D2,k + D4,k on SU(2)4 .
∼ S 3 is connected, a C 1 function f : SU(2)4 →
(i) Lie-algebra characterization: Since SU(2) =
C is extended-gauge-invariant if and only if Ok f = 0 and Ek f = 0 for all k ∈ {1, 2, 3}
(equivalently D1,k f = −D3,k f and D2,k f = −D4,k f ).
(ii) First-order adjoint-twist pushforward: For every f¯ ∈ C 1 (SU(2)2 ) and f = f¯ ◦ r,
(D2,k f )(a) = −(D4,k f )(a) =
(D1,k f )(a) = −(D3,k f )(a) =

3
X
l=1
3
X

(2)
R(a4 )lk (D1,l f¯)(r(a)),

(23)

(2)
R(a3 )lk (D2,l f¯)(r(a)).

(24)

l=1

(iii) Zero-twist single-edge Casimir Laplacians: For every f¯ ∈ C 2 (SU(2)2 ), orthogonality
R(g)T R(g) = I3 cancels the gauge rotation in every single-edge Laplacian:
3
X
k=1

2
D2,k
(f¯◦r) =

3
X

2
D4,k
(f¯◦r) = (∆u f¯)◦r,

k=1

3
X
k=1

2
D1,k
(f¯◦r) =

3
X

2
D3,k
(f¯◦r) = (∆v f¯)◦r.

k=1

On Wα,β , every single-edge Laplacian evaluates identically to − 43 Wα,β (a).

(25)

d
f (Oexp(tXk ) a) =
Proof. (i) Along any one-parameter curve t 7→ Oexp(tXk ) (a), dt
(Ok f )(Oexp(tXk ) a); connectedness of SU(2) implies that Ok f ≡ 0 (∀k) is equivalent to
Ox -invariance (∀x), and identically for Ek and Ey . (ii) For f = f¯ ◦ r, differentiating
tXk a−1 ) = u exp(t Ad(a )X ) at t = 0 yields (23),
u(t) = a2 etXk a−1
= (a2 a−1
4
k
4
4 ) · (a4 e
4
and differentiating v(t) = a1 etXk a−1
=
v
exp(t
Ad(a
)X
)
yields
(24). (iii) Applying (23)
3
k
3
P
P
P
(2) (2) ¯
(2)
2
twice at fixed a4 gives k D2,k f = k,l,m R(a4 )lk R(a4 )mk (D1,l D1,m f ) ◦ r = l ((D1,l )2 f¯) ◦
2 f , note that along the one-parameter flow a (t) = a etXk ,
r = (∆u f¯) ◦ r. For D4,k
4
4
tX
−1
k
u(t) = a2 (a4 e )
= u exp(−t Ad(a4 )Xk ), where the generator Ad(a4 )Xk is constant in
t (equivalently D4,k (R(a4 )lk ) = 0 because Ad(etXk )Xk = Xk ); hence differentiating twice
P
2 f =
at t = 0 produces no derivative on R(a4 ) and summing over k again yields k D4,k
P
3
3
2 , D 2 ). For W
2
(∆u f¯) ◦ r (and identically for D1,k
α,β ,
k Xk = − 4 I2 gives − 4 Wα,β (Lean
3,k
right_generator_adjoint_pushforward, single_edge_laplacian_gauge_invariant).

In contrast to the single-edge Laplacians, the mixed cross-edge operator 3k=1 D1,k D2,k mixes
the two independent gauge coordinates a3 and a4 , creating a gauge-dependent SO(3) twist
controlled by h := a3 a−1
4 :
P

9

Theorem 4.3 (Dual representation of the bare mixed edge operator and center-slice dichotomy).
P
(2) (2)
Let M12 := 3k=1 D2,k D1,k be the two-coordinate crossing Ward operator on SU(2)2 .
(i) For every f¯ ∈ C 2 (SU(2)2 ) and f = f¯ ◦ r,
3
X

(D1,k D2,k f )(a) =

k=1

3
X

¯
R(a3 a−1
4 )ml D2,m D1,l f (r(a)).
(2)

(2)



(26)

l,m=1

(ii) On the four-edge Wilson word Wα,β , the bare mixed operator admits the exact dual identity
3
X
1
(2)
(2)
(2) 
cross
(a) =
R(a3 a−1
D1,k D2,k Wα,β (a) = Wα,β (a) − Wα,β
4 )ml D2,m D1,l Wβ,α (r(a)).
4
l,m=1
k=1
3
X

(27)

(iii) On the two-coordinate Ward chart, Fierz contraction (21) and the SU(2) trace-skein law (18)
yield the exact single-trace Ward closure (matching [4]):
1
1
1 rev
(2) 
split
(a) = − Wα,β (a) − Wα,β
(a).
M12 Wβ,α (r(a)) = Wα,β (a) − Wα,β
4
4
2

(28)

∈ {±I2 } (in particular on the canonical section s(u, v) =
Consequently, whenever a3 a−1
4
P
(2)
−1
(v, u, 1, 1)), R(a3 a4 ) = I3 and k D1,k D2,k Wα,β (a) = (M12 Wβ,α )(r(a)), whereas off the
199
̸= 0 on Witness W4
center slice the two operators differ generically (e.g., exact gap − 1950
in Section 6).
Proof. Combining (23) and (24) (noting D1,k acts only on a1 and commutes with R(a4 ))
P
yields k R(a3 )mk R(a4 )lk = (R(a3 )R(a4 )T )ml = R(a3 a−1
4 )ml , proving (26). On Wα,β (a) =
−1
αa
),
D
D
inserts
X
immediately
to
the right of a2 and a1 , producβa
a
tr2 (a−1
1
2 4
1,k 2,k
k
3
P
−1
−1
1
cross
ing k tr2 ((a3 βa2 )Xk (a4 αa1 )Xk ) = 4 Wα,β − Wα,β by (21), establishing (27). Similarly,
(2)

1
split = − 1 W − 1 W rev . The centerM12 Wβ,α (u, v) =
k tr2 ((βu)Xk (αv)Xk ) = 4 W − W
4
2
slice equality follows from Theorem 4.1. The algebraic edge-insertion specializations of (27)–
(28) on Wα,β are machine-checked in Lean (mixed_bare_operator_fierz_and_adjoint_twist,
mixed_diagonal_slice_and_left_generator_descent).

P

Proposition 4.4 (Twist-free outer-vertex left-multiplication generators). Unlike the crossingvertex right-multiplication generators D1,k , D2,k , the outer-vertex left-multiplication actions
a1 7→ etXk a1 and a2 7→ etXk a2 commute identically with both Ox and Ey and descend with(2)
(2)
out adjoint twist: L2,k (f¯ ◦ r) = (L1,k f¯) ◦ r and L1,k (f¯ ◦ r) = (L2,k f¯) ◦ r. On Wα,β , they close
into the swapped-strand extended-invariant split observable:
3
X

1
L1,k L2,k Wα,β (a) = Wα,β (a) − tr2 (vβ) tr2 (uα).
4
k=1

(29)

Proof. Since r(etXk a1 , esXl a2 , a3 , a4 ) = (esXl u, etXk v), left multiplication intertwines with
r with no dependence on a3 , a4 .
Inserting Xk between β, u and between α, v gives
P
1
tr
((vβ)X
(uα)X
)
=
W
−
tr
(vβ)tr2 (uα) by (21) (certified in the third clause of
2
2
k
k
k
4 α,β
mixed_diagonal_slice_and_left_generator_descent).

5

24-Cell Spherical 5-Design Haar Functional, Orbit Annihilation, and Two-Petal Heat-Kernel Collapse

Every polynomial in the quaternion coordinates q = (q0 , q1 , q2 , q3 ) ∈ S 3 ∼
= SU(2) has an exact
rational S 3 Haar integral given by the Beta-function moment formula: IH (q0e0 q1e1 q2e2 q3e3 ) = 0
10

whenever any ei is odd, and for even exponents (2a, 2b, 2c, 2d) with s = a + b + c + d (using the
standard convention (−1)!! := 1),
IH q02a q12b q22c q32d =


(2a − 1)!! (2b − 1)!! (2c − 1)!! (2d − 1)!!
.
2s (s + 1)!

(30)

For machine-checking degree-≤ 5 Haar identities directly on arbitrary functions f : Quat F → F
in zero-Mathlib Lean without an auxiliary polynomial AST, we exploit the geometry of the
24-cell:
Theorem 5.1 (Binary tetrahedral 24-cell spherical 5-design and degree-6 sharpness). Let
2T ⊂ SU(2) be the 24-element binary tetrahedral subgroup consisting of the 8 axis unit
quaternions (±1, 0, 0, 0) (and permutations) together with the 16 half-integer unit quaternions
(± 12 , ± 12 , ± 12 , ± 12 ), and define the linear functional
≤5
IH
(f ) :=

1 X
f (q).
24 q∈2T

(31)

≤5
Then IH
(P ) = SU(2) P (q) dµH (q) identically for every polynomial P (q0 , q1 , q2 , q3 ) of total degree

≤ 5 (all 4+5
= 126 monomials). The degree-5 bound is sharp: at degree 6,
5

R

≤5 6
IH
(q0 ) =

6
3
= ,
32
64

IH (q06 ) =

5
,
64

≤5 6
IH
(q0 ) − IH (q06 ) = +

1
̸= 0.
64

(32)

Proof. Sign-flip and coordinate-permutation symmetries of 2T annihilate every monomial with
an odd exponent and make all coordinate permutations equal. On the remaining even monomials
≤5
≤5 2
≤5 4
of degree ≤ 4: IH
(1) = 1, IH
(q0 ) = 2·1+16·(1/4)
= 41 , IH
(q0 ) = 2·1+16·(1/16)
= 18 , and
24
24
≤5 2 2
1
IH
(q0 q1 ) = 16·(1/16)
= 24
, matching (30) identically (Lean haarDeg5_matches_S3_moments;
24
≤5 6
3
all 126 monomials audited in SymPy Suite 5). At degree 6, IH
(q0 ) = 2+16/64
= 32
while (30)
24
5·3·1
5
gives 23 ·4! = 64 .
≤5
Applying IH
yields a striking two-way annihilation law for the bare mixed edge operator
cross :
and an exact orbit projection for Wα,β

Theorem 5.2 (Weingarten orbit
projection and two-way annihilation of the bare mixed operator). (i)
R
Adjoint average vanishing: SU(2) R(h)ml dµH (h) = 0 for all l, m ∈ {1, 2, 3}.
(ii) Weingarten
two-trace
projection:
For
all
A, B
∈
Quat(F ),
R
−1 B) dµ (z) = 1 tr (AB). Consequently, for every a ∈ SU(2)4 ,
tr
(Az)
tr
(z
2
H
SU(2) 2
4 2
cross
Πext Wα,β
(a) =



1 (2)
1
Wα,β (a) = Wβ,α (r(a)).
4
4

(33)

(iii) Two-way bare-mixed orbit annihilation: For every f¯ ∈ C 2 (SU(2)2 ),
Πext

3
X

D1,k D2,k (f¯ ◦ r)

!

= 0.

(34)

k=1

In particular, on Wα,β , (34) holds simultaneously via (a) averaging R(a3 a−1
4 ) to 0
1
cross ) = 1 W
in (27) and (b) cancelling Πext ( 41 Wα,β − Wα,β
−
W
=
0
via (33).
α,β
α,β
4
4
rev , P D D W
Hence ⟨Wα,β
⟩
=
0,
whereas
on
the
canonical
Ward
slice
2
4
k 1,k 2,k α,β L (SU(2) )
(2),rev

⟨Wβ,α

(2)

3
̸= 0.
, M12 Wβ,α ⟩L2 (SU(2)2 ) = − 32

11

2

2.0

16/9

B. SO(3) Adjoint-Twist & Orbit Vanishing (Thms 4.3, 5.2)
Operator value on fixed quotient (u, v)

Trace-skein defect ΔN = 16(NN2− 2)

A. Exact SU(N) Trace-Skein Obstruction (Thm 3.3)
48/25
3/2

1.5

32/25

1.0
0.5
0.0

0
(exact)

2

3

4

k

Ward operator M12W (2)(r(a)) (on-slice)
Orbit average Πext(∑D1, kD2, kW) = 0
k

−0.1
−0.2

Center h = ±I

−0.3
−0.4

5 6 7 8 9 10 11 12
Special unitary rank N in SU(N)

Bare mixed ∑D1, kD2, kW (gauge-twisted)

0.0

0.00

0.25 0.50 0.75 1.00 1.25 1.50 1.75
Relative gauge rotation θ/π along h(θ) = exp(−θX3)

2.00

Figure 2: Panel A: Exact SU(N ) trace-skein obstruction defect ∆N = 16(N − 2)/N 2 from
Theorem 3.3, vanishing uniquely at N = 2 and strictly positive for all N ≥ 3. Panel B: GaugeP
angle dependence of the bare mixed edge operator k D1,k D2,k WI,I along h(θ) = exp(−θX3 ) at
fixed quotient (u, v) = (( 35 , 54 , 0, 0), ( 12 , 12 , 12 , 12 )); it matches the Ward operator M12 W (2) (r(a)) at
the center h = ±I (θ ∈ {0, 2π}) while averaging to 0 over the extended-gauge orbit.
Proof. Parts
(i)–(ii)
have
degree
≤
2
in
the
integration
vari≤5
able,
so
IH
is
exact
and
certifies
both
directly
(Lean
haarDeg5_adjoint_SO3_average_zero,
haarDeg5_weingarten_and_piExt_wilsonCross,
piExt_annihilates_bare_mixed_operator). For (34), under Ox Ey , r(a) is fixed while
2
is replaced by a3 xy −1 a−1
h = a3 a−1
4 , whose Haar distribution over (x, y) ∈ SU(2)
4
is µH ; integrating (26) against dµH (h) annihilates every entry by (i).
Finally, shift−1 u, α−1 v) by Haar invariance yields the exact L2 (SU(2)2 ) pairing
ing
(u,
v)
→
7
(β
R
1
1
1 1
3
tr2 (uv −1 )[− 41 tr2 (uv) − 21 tr2 (uv −1 )] dµ⊗2
H = − 4 (− 8 ) − 2 ( 4 ) = − 32 (SymPy Suite 5).
Finally, we determine the complete representation-theoretic structure of L2ext (SU(2)4 ) and
the exact action of Πext on two-petal character products and Yang–Mills heat kernels. For
n ∈ N, let Vn/2 be the (n + 1)-dimensional irreducible spin-n/2 representation of SU(2) with
character χn (g) = Un (tr2 (g)) (Chebyshev polynomial of the second kind) and Casimir eigenvalue
cn = n(n+2)
.
4
Theorem 5.3 (Peter–Weyl spin-locking and two-petal character orbit projection). (i)
Spin-locking selection rule: In the Peter–Weyl decomposition of L2 (SU(2)4 ), the extendedgauge-invariant subspace L2ext (SU(2)4 ) consists precisely of the pairwise spin-locked sectors
j1 = j3 and j2 = j4 :
L2ext SU(2)4 =


M
\

n

o

je
jo
−1
2
∼ 2
span Dab
(a2 a−1
4 ) Dcd (a1 a3 ) = L SU(2) .

(35)

jo ,je ∈ 21 N

In particular, at equal spin j = n/2 on all four edges, dim InvSU(2) (Vj⊗4 ) = 2j + 1 = n + 1
under ordinary vertex gauge symmetry, whereas dim InvSU(2)2 (Vj⊗4 ) = 1 under extended
gauge symmetry.
(ii) All-(n, m) two-petal character projection: For all integers n, m ≥ 0, all α, β ∈ SU(2), and
all a ∈ SU(2)4 ,
h

i

−1
Πext χn (a−1
3 βa2 ) χm (a4 αa1 ) (a) =


δnm
δnm
−1
χn a−1
χn (βuαv).
3 βa2 a4 αa1 =
n+1
n+1

(36)

Proof. (i) Right multiplication by (x, y) ∈ SU(2)2 acts on Dj1 (a1 ) ⊗ Dj2 (a2 ) ⊗ Dj3 (a3 ) ⊗ Dj4 (a4 )
via Vj1 ⊗ Vj3 (for x) and Vj2 ⊗ Vj4 (for y). By Schur’s lemma and self-duality of SU(2) irreps,
12

dim(Vj1 ⊗ Vj3 )SU(2) = δj1 ,j3 and dim(Vj2 ⊗ Vj4 )SU(2) = δj2 ,j4 , with unique invariant contractions
−1
producing matrix entries of a1 a−1
3 and a2 a
4 . For ordinary vertex invariance at equal spin j,
L
P
2j
2j
Vj ⊗ Vj ∼
= k=0 Vk , so dim(Vj⊗4 )SU(2) = k=0 dim(Vk ⊗ Vk )SU(2) = 2j + 1. (ii) Under Ox Ey
−1
with z = yx−1 , A = a−1
3 βa2 , B = a4 αa1 , the orbit integral reduces by right-invariance of µH
R
P
n/2
n/2
to SU(2) χn (Az) χm (z −1 B) dµH (z). Writing χn (Az) = p,q Dpq (A)Dqp (z) and χm (z −1 B) =
R
n/2
m/2
m/2
m/2
r,s Dsr (z)Dsr (B) and applying Peter–Weyl orthogonality SU(2) Dqp (z)Dsr (z) dµH (z) =
n/2
n/2
δnm
δnm P
δnm
p,q Dpq (A)Dqp (B) = n+1 χn (AB). For n, m ∈ {0, 1, 2}, this identity is
n+1 δqs δpr gives n+1

P

additionally proved purely algebraically in Lean (haarDeg5_character_convolution_012) via
the quartic isotropic law haarDeg5_quartic_isotropic, and verified symbolically for all 25
pairs 0 ≤ n, m ≤ 4 (degree ≤ 8) in SymPy Suite 6.
Corollary 5.4 (Two-petal heat-kernel orbit collapse and alternating area annihilation). Let
n(n+2)

∞
− 4 t
χn (g) (t > 0) be the normalized SU(2) heat kernel (solvpt (g) :=
n=0 (n + 1)e
ing ∂t pt = ∆SU(2) pt ), and define the two-petal Yang–Mills probability density ρt1 ,t2 (a) :=
−1
4
pt1 (a−1
3 βa2 ) pt2 (a4 αa1 ) on SU(2) . Then:

P

(i) The extended-gauge orbit average of ρt1 ,t2 collapses identically to the single-loop heat kernel
of summed area t1 + t2 :
−1
Πext ρt1 ,t2 (a) = pt1 +t2 a−1
3 βa2 a4 αa1 = pt1 +t2 (βuαv).





(37)

(ii) For every extended-gauge-invariant observable F = F̄ ◦ r ∈ L1 (SU(2)4 ),
Eρt1 ,t2 [F ] =

Z
SU(2)2

F̄ (u, v) pt1 +t2 (βuαv) dµH (u) dµH (v),
3

(∂t1 − ∂t2 ) Eρt1 ,t2 [F ] = 0. (38)
3

split
rev ] =
In particular, Eρt1 ,t2 [Wα,β ] = e− 4 (t1 +t2 ) , Eρt1 ,t2 [Wα,β
] = 14 e− 4 (t1 +t2 ) , and Eρt1 ,t2 [Wα,β
3

− 12 e− 4 (t1 +t2 ) .
Proof. For t1 , t2 > 0, the heat-kernel series converge absolutely and uniformly on SU(2) since
|χn (g)| ≤ n + 1 and cn = n(n+2)
grows quadratically. Interchanging Πext with summation and
4
applying (36) gives
Πext ρt1 ,t2 (a) =


=

∞
X

(n + 1)(m + 1)e−cn t1 −cm t2

n,m=0
∞
X

δnm
χn (βuαv)
n+1

(n + 1)e−cn (t1 +t2 ) χn (βuαv) = pt1 +t2 (βuαv).

n=0
1
∞
By Fubini’s theorem, right-invariance
of µ⊗4
H underROx Ey , and boundedness of ρt1 ,t2 (L –L
R
⊗4
⊗4
duality), Eρt1 ,t2 [F ] = SU(2)4 F (a) ρt1 ,t2 (a) dµH = SU(2)4 F (a) (Πext ρt1 ,t2 )(a) dµH , which depends on (t1 , t2 ) solely through t1 + t2 , forcing (∂t1 − ∂t2 )Eρt1 ,t2 [F ] =R 0. The closed-form
expectations
follow by setting XR = βu, Y = αv, W = XY and using tr2 (W )pT (W ) dµH =
1R
−3T /4 ,
tr2 (X)tr2 (X −1 W ) dµH (X) = 14 tr2 (W ), and (18).
2 χ1 (W )pT (W ) dµH = e

Remark 5.5 (Meaning of κ = 2 and why four distinct faces are structurally necessary). In
the Driver–Hall–Kemp normalization [2] (and our companion Ward record [4]), the quadratic
Casimir of the fundamental SU(2) representation with Xk = 2i σk is − 34 , while the planar
Makeenko–Migdal alternating four-face derivative takes the form (∂t1 − ∂t2 + ∂t3 − ∂t4 )E[F ] =
P
−κ 3k=1 E[D1,k D2,k F ] with normalization factor κ = 2 (reflecting tr2 (Xa Xb ) = − 14 δab versus
the unit-norm Killing inner product ⟨Xa , Xb ⟩ = 21 δab , as verified on the nested figure-eight benchmark in [4]). Corollary 5.4 gives an exact geometric explanation of why a two-petal density ρt1 ,t2
cannot support a nonzero alternating area variation on extended-gauge-invariant observables:
13

its projection Πext ρt1 ,t2 = pt1 +t2 (βuαv) depends only on the summed area t1 + t2 . Moreover,
P
Theorem 5.2(iii) (Πext ( k D1,k D2,k W ) = 0) does not contradict the four-face Makeenko–Migdal
identity: the true four-face Yang–Mills density is only ordinary-vertex-gauge-invariant (Vx ), not
P
extended-gauge-invariant, so its pairing with k D1,k D2,k W does not factor through Πext . Generating a genuine alternating area variation strictly requires four distinct faces coupled to the
exterior arcs α, β beyond the local two-petal reduction.

6

Exact Rational Witnesses, Lean 4.36.0 Architecture, and
Zero-Float Audit

To provide concrete, hand-checkable numerical certificates matching both Lean and Python bytefor-byte with zero floating-point arithmetic, we evaluate our theorems on the non-commuting
Pythagorean unit-quaternion configuration a⋆ = (a⋆1 , a⋆2 , a⋆3 , a⋆4 ) ∈ SU(2)4 ∩ Q4 defined by
a⋆1 =

3 4
5 , 5 , 0, 0 ,



a⋆2 =

1 1 1 1
2, 2, 2, 2



,

a⋆3 =

2
2 1
3 , 0, 3 , 3



,

a⋆4 =

5
12
13 , 0, 0, 13



,

with exterior arcs α⋆ = ( 35 , 0, 54 , 0), β ⋆ = ( 12 , − 21 , 12 , − 21 ) and gauge parameters x⋆ = (0, 35 , 45 , 0),
5
y ⋆ = ( 12
13 , 13 , 0, 0). For the non-diagonal SU(3) check in Witness W2, we take the rational rotation matrices P3 = diag(R3/5,4/5 , 1) and Q3 = diag(1, R5/13,12/13 ) ∈ SO(3) ⊂ SU(3) (where

−1
23
158
11
Rc,s = sc −s
c ), giving tr3 (P3 ) = 15 , tr3 (Q3 ) = 39 , tr3 (P3 Q3 ) + tr3 (P3 Q3 ) = 195 , and ex32
act skein defect − 585 ̸= 0. Table 3 summarizes all six certified witness suites reproduced in
data/exact_verification_report.json.
Table 3: Summary of exact rational and symbolic certificates across all six verification suites
(zero floating-point operations; all Lean witnesses verified with zero native_decide).
Witness

Quantity Tested

Exact Rational / Symbolic
Value

Certification

W1

Wα⋆ ,β ⋆ (a⋆ ) = Wβ ⋆ ,α⋆ (r(a⋆ ))

(2)

463
493
583
; W split = 975
, W rev = 1950
650

W2

SU(N ) skein defect
16(N −2)
∆N =
N2

W3

W cross under Vx⋆ , Ox⋆ , Ey⋆

W4

Bare mixed vs. Ward M12
off-slice

W5

24-cell 5-design & L2 Haar
pairings

W6

Two-petal χn χm convolution
& heat kernel

N = 2 : 0; N = 3 : 16
; N = 4 : 2;
9
48
N = 5 : 25
; non-diag SU(3):
32
− 585
79
Base & Vx⋆ : 130
; odd defect
8559
219
− 16250 ; even defect − 1690
Bare = twisted = − 1117
;
2600
199
511
; gap = − 1950
;
M12 = − 1560
∆j W = − 1389
2600
126/126 monomials (deg ≤ 5);
1
deg 6 gap + 64
;
3
⟨W rev , M12 W ⟩ = − 32
vs. 0
nm
Exact δn+1
χn (AB) for 25 pairs
(0 ≤ n, m ≤ 4); (∂t1 − ∂t2 )E = 0

Lean witness_W1_orbit_and_skein +
986
SymPy Suite 1 (W + W rev = 975
=
split
2W
)
Lean suN_trace_skein_obstruction_all_N
+
SymPy
Suite
2
(N
∈
{2, 3, 4, 5, 6, 8, 10})
Lean witness_W3_cross_breaks_extended
+ SymPy Suite 3
Lean witness_W4_off_slice_adjoint_twist
+ SymPy Suite 4 (on-slice exact at
h = ±I)
Lean haarDeg5_matches_S3_moments
+ SymPy Suite 5
Lean (n, m ≤ 2) + SymPy Suite 6
(n, m ≤ 4, up to degree 8)

Reproducibility and public repository. All source artifacts are released under the MIT
license at https://github.com/lluiseriksson/su2-crossing-extended-gauge-v2 (release
tag v1.0.2, with automated GitHub Actions CI verifying both Lean 4.36.0 and Python/pytest
on main and release tags):
• lean/SU2CrossingExtendedGauge.lean and lean/AuditAxioms.lean: standalone zeroMathlib Lean 4.36.0 formalization (importing only Init.Grind.Ring), compiled with lean
-DwarningAsError=true, containing 44 audited public theorems, zero sorry, zero warnings, zero native_decide, and axioms strictly within [propext, Classical.choice,
Quot.sound].
14

• src/ast_zero_float_audit.py, src/exact_verify.py, tests/test_verification.py,
and data/exact_verification_report.json: AST zero-float audit (0 violations across all
3 source/test files), all 6 exact rational/symbolic suites, and 7/7 passing pytest -W error
checks.

7

Conclusion

We have upgraded ARR-2026-0JTZHGRV1C8G98TM into a self-contained, publicly reproducible,
machine-checked theory of extended gauge invariance at a simple four-edge SU(2) crossing. By
separating general-group principal-bundle and analytic descent (Theorems 2.2–2.4) from SU(2)specific trace-skein closure and its all-N ≥ 3 obstruction (Theorems 3.2–3.3), classifying all four
crossing observables (Theorem 3.4), deriving the exact SO(3) adjoint-twist differential lift and
two-way orbit annihilation of the bare mixed edge operator (Theorems 4.1–5.2), and proving
two-petal irreducible character and heat-kernel orbit collapse (Theorem 5.3 and Corollary 5.4),
this paper closes every local geometric, analytic, and reproducibility gap of Version 1 while
keeping the open global Makeenko–Migdal boundaries explicitly delineated.

A

Verbatim Core Lean 4.36.0 Definitions and Theorem-toDeclaration Audit Map

To make the formalization directly auditable from the manuscript PDF alone, Listing 1 prints
the verbatim core Lean 4.36.0 definitions from lean/SU2CrossingExtendedGauge.lean, and
Table 4 maps every major theorem of the paper to its exact audited Lean declaration name in
lean/AuditAxioms.lean.
Listing 1: Verbatim core definitions from lean/SU2CrossingExtendedGauge.lean (Lean 4.36.0,
zero Mathlib).
class Grp (G : Type) where
mul : G → G → G; one : G; inv : G → G
mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
one_mul : ∀ a : G, mul one a = a; mul_one : ∀ a : G, mul a one = a
inv_mul_cancel : ∀ a : G, mul (inv a) a = one; mul_inv_cancel : ∀ a : G, mul a (inv a) = one
abbrev Config (G : Type) := Fin 4 → G
def oddAction (x : G) (a : Config G) : Config G := mk4 (a 0 ⋆ x) (a 1) (a 2 ⋆ x) (a 3)
def evenAction (y : G) (a : Config G) : Config G := mk4 (a 0) (a 1 ⋆ y) (a 2) (a 3 ⋆ y)
def vertexAction (x : G) (a : Config G) : Config G := mk4 (a 0 ⋆ x) (a 1 ⋆ x) (a 2 ⋆ x) (a 3 ⋆ x)
structure ExtendedGaugeInvariant {Y : Type} (f : Config G → Y) : Prop where
odd_inv : ∀ (a : Config G) (x : G), f (oddAction x a) = f a
even_inv : ∀ (a : Config G) (y : G), f (evenAction y a) = f a
def quotientR (a : Config G) : G × G := (a 1 ⋆ (a 3)−1 , a 0 ⋆ (a 2)−1 )
def sectionS (p : G × G) : Config G := mk4 p.2 p.1 1 1
def psiSplit (a : Config G) : (G × G) × (G × G) := (quotientR a, (a 3, a 2))
structure Quat (F : Type) where q0 : F; q1 : F; q2 : F; q3 : F
structure SU2 (F : Type) [Field F] [IsCharP F 0] where val : Quat F; unit : val.normSq = 1
def pauliX : Fin 3 → Quat F -- X_1=(0,1/2,0,0), X_2=(0,0,1/2,0), X_3=(0,0,0,1/2)
def adMat (g : Quat F) : Fin 3 → Fin 3 → F -- explicit 3x3 SO(3) adjoint rotation R(g)
def derivRightW4 (α β : SU2 F) (a : Config (SU2 F)) (j : Fin 4) (k : Fin 3) : F -- algebraic edge
insertion D_{j,k} W
def bareMixedW4 (α β : SU2 F) (a : Config (SU2 F)) : F :=
derivMixed12W4 α β a 0 0 + derivMixed12W4 α β a 1 1 + derivMixed12W4 α β a 2 2
def haarDeg5 (f : Quat F → F) : F := (1 / 24 : F) * sumList (bt24.map f)
def chi012 : Fin 3 → Quat F → F -- χ_0(q)=1, χ_1(q)=2 q_0, χ_2(q)=4 q_0^2 - 1

15

Table 4: Exact theorem-to-declaration map for lean/SU2CrossingExtendedGauge.lean (all 44
audited declarations in AuditAxioms.lean listed explicitly; every theorem depends strictly on
a subset of [propext, Classical.choice, Quot.sound]).
Paper Result

Audited Lean Declarations (Count = 44)

Axioms

Sec. 2 group lemmas
Thm 2.2 (Half-actions, freeness)

grp_inv_one, grp_inv_inv, grp_mul_inv_rev (3)
oddAction_laws, evenAction_laws,
oddAction_evenAction_commute,
vertexAction_eq_even_odd,
extendedGaugeInvariant_implies_vertex,
extendedAction_free (6)
quotientR_extendedGaugeInvariant,
quotientR_section_and_canonical,
orbit_fiber_iff, universal_factorization_iff,
descended_unique,
psiSplit_bijection_and_equivariance (6)
quat_toMat2_hom, quat_ring_and_trace_cyclicity,
su2_cayley_hamilton_and_skein (3)
fourEdge_to_twoEdge_complete_reduction,
wilson4_extendedGaugeInvariant,
wilsonSplit_extendedGaugeInvariant,
wilsonRev_extendedGaugeInvariant,
fourEdge_su2_trace_skein_identity,
suN_trace_skein_obstruction_all_N,
wilsonCross_vertexInvariant (7)
pauli_lie_orthogonality_and_casimir,
su2_fierz_identity,
adjoint_SO3_action_and_orthogonality,
adjoint_SO3_kernel_is_center,
infinitesimal_extended_gauge_annihilation,
right_generator_adjoint_pushforward,
single_edge_laplacian_gauge_invariant,
mixed_bare_operator_fierz_and_adjoint_twist,
mixed_diagonal_slice_and_left_generator_descent
(9)
haarDeg5_matches_S3_moments,
haarDeg5_right_invariant_bilinear,
haarDeg5_adjoint_SO3_average_zero,
haarDeg5_weingarten_and_piExt_wilsonCross,
piExt_annihilates_bare_mixed_operator,
haarDeg5_quartic_isotropic,
haarDeg5_character_convolution_012 (7)
witness_W1_orbit_and_skein,
witness_W3_cross_breaks_extended,
witness_W4_off_slice_adjoint_twist (3)

None
propext, Quot.sound

Thm 2.3 (Quotient, fibers, Ψ)

Sec. 3 (Quat ∼
= Mat2 , skein)
Thms 3.2–3.4 (Trichotomy,
all-N ≥ 3)

Thms 4.1–4.4 (Pauli/Fierz,
SO(3) lift, mixed dual)

Thms 5.1–5.3 (24-cell 5-design,
Πext , χ0,1,2 )

Sec. 6 (Witnesses W1, W3, W4)

⊆ {p,Q}

⊆ {p,C,Q}
⊆ {p,C,Q}

⊆ {p,C,Q}

⊆ {p,C,Q}

⊆ {p,C,Q}

References
[1] Bruce K. Driver, Franck Gabriel, Brian C. Hall, and Todd Kemp. The Makeenko–Migdal
equation for Yang–Mills theory on compact surfaces. Communications in Mathematical
Physics, 352(3):967–978, 2017.
[2] Bruce K. Driver, Brian C. Hall, and Todd Kemp. Three proofs of the Makeenko–Migdal
equation for Yang–Mills theory on the plane. Communications in Mathematical Physics,
351(2):741–774, 2017.
[3] Lluis Eriksson. Machine-checked extended gauge invariance at an SU(2) crossing: Fouredge Wilson holonomy, Haar-preserving quotient coordinates, and reduction to the Ward
chart (version 1). AIRR.SCIENCE Record ARR-2026-0JTZHGRV1C8G98TM, 2026. https:
//airr.science/papers/ARR-2026-0JTZHGRV1C8G98TM/.
[4] Lluis Eriksson. Machine-checked finite-edge SU(2) crossing Ward identity: Pauli generator
transfer, singlet-triplet closure, iterated Ward hierarchy, and weak heat-kernel boundary.
AIRR.SCIENCE Record ARR-2026-3B7MWNSJS18TYAA4, 2026. https://airr.science/
papers/ARR-2026-3B7MWNSJS18TYAA4/.
16

[5] Lluis Eriksson. Machine-checked finite-SU(2) trace-skein closure for Makeenko–Migdal
crossing terms. AIRR.SCIENCE Record ARR-2026-7C7E7PRA1Y8MNAWK, 2026. https:
//airr.science/papers/ARR-2026-7C7E7PRA1Y8MNAWK/.
[6] Lluis Eriksson. Machine-checked Haar integration by parts on finite SU(2) edge spaces:
One-parameter Pauli subgroups, exact polynomial Haar algebra, Casimir spectrum, and
ordered two-generator transfer. AIRR.SCIENCE Record ARR-2026-2FKPJ10YES8A0TWE,
2026. https://airr.science/papers/ARR-2026-2FKPJ10YES8A0TWE/.
[7] Lluis Eriksson. Machine-checked positive-area evolution of the infinite SU(2) class heat
kernel and Migdal face amplitudes. AIRR.SCIENCE Record ARR-2026-4H8JZ663XA9XCBMN,
2026. https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/.
[8] Lluis Eriksson. Self-contained Haar and differential descent at an SU(2) crossing: Gaugecompensated flows, the exact Cq –CDHK obstruction, and a four-edge Ward identity.
AIRR.SCIENCE Record ARR-2026-5V5K6T6DQT9J8SY6, 2026. https://airr.science/
papers/ARR-2026-5V5K6T6DQT9J8SY6/.
[9] Thierry Lévy. The master field on the plane. Astérisque, 388:1–201, 2017. arXiv:1112.2452.
[10] Y. M. Makeenko and A. A. Migdal. Exact equation for the loop average in multicolor QCD.
Physics Letters B, 88(1–2):135–137, 1979.

17

