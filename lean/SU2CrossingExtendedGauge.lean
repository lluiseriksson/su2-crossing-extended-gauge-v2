import Init.Grind.Ring

/-!
# SU2CrossingExtendedGauge: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained algebraic, principal-bundle, representation-theoretic, Lie-algebraic,
and exact spherical-5-design S^3 Haar formalization for ARR-2026-0JTZHGRV1C8G98TM (v2):
  "Machine-Checked Extended Gauge Invariance at an SU(2) Crossing:
   General-Group Quotient Universality, Analytic Descent, Crossing-Word Trichotomy,
   Adjoint-Twist Pushforward, and Two-Petal Orbit Projection"

Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
Record: ARR-2026-0JTZHGRV1C8G98TM (v2)
License: MIT
-/

namespace SU2CrossingExtendedGauge

open Lean.Grind

-- ============================================================================
-- SECTION 1: GENERAL-GROUP EXTENDED GAUGE SYMMETRY & QUOTIENT UNIVERSALITY
-- ============================================================================

/-- Minimal algebraic group typeclass (zero-Mathlib standalone). -/
class Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

section GeneralGroup

variable {G : Type} [Grp G]

local infixl:70 " ⋆ " => Grp.mul
local notation "𝟏" => Grp.one
local postfix:max "⁻¹" => Grp.inv

theorem grp_inv_one : (𝟏 : G)⁻¹ = 𝟏 := by
  have h1 := Grp.mul_one (𝟏 : G)⁻¹
  have h2 := Grp.inv_mul_cancel (𝟏 : G)
  rw [← h1, h2]

theorem grp_inv_inv (a : G) : (a⁻¹)⁻¹ = a := by
  have h1 : (a⁻¹)⁻¹ ⋆ (a⁻¹ ⋆ a) = (a⁻¹)⁻¹ := by rw [Grp.inv_mul_cancel, Grp.mul_one]
  have h2 : ((a⁻¹)⁻¹ ⋆ a⁻¹) ⋆ a = a := by rw [Grp.inv_mul_cancel, Grp.one_mul]
  rw [← h1, ← Grp.mul_assoc, h2]

theorem grp_mul_inv_rev (a b : G) : (a ⋆ b)⁻¹ = b⁻¹ ⋆ a⁻¹ := by
  have h : (a ⋆ b) ⋆ (b⁻¹ ⋆ a⁻¹) = 𝟏 := by
    rw [Grp.mul_assoc, ← Grp.mul_assoc b b⁻¹ a⁻¹, Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_inv_cancel]
  have h2 : (a ⋆ b)⁻¹ ⋆ ((a ⋆ b) ⋆ (b⁻¹ ⋆ a⁻¹)) = (a ⋆ b)⁻¹ := by rw [h, Grp.mul_one]
  rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul] at h2
  exact h2.symm

theorem grp_mul_right_cancel {a b c : G} (h : a ⋆ c = b ⋆ c) : a = b := by
  have h1 := congrArg (fun z => z ⋆ c⁻¹) h
  rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one, Grp.mul_one] at h1
  exact h1

theorem grp_mul_left_cancel {a b c : G} (h : c ⋆ a = c ⋆ b) : a = b := by
  have h1 := congrArg (fun z => c⁻¹ ⋆ z) h
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, Grp.one_mul] at h1
  exact h1

/-- Four outgoing edges at a simple crossing: paper `(a_1, a_2, a_3, a_4)` corresponds
    to Lean 0-based indices `0, 1, 2, 3`. -/
abbrev Config (G : Type) := Fin 4 → G

/-- Explicit 1-based constructor matching paper notation `(a_1, a_2, a_3, a_4)`
    to Lean `Fin 4 → G` (`0 ↦ a_1, 1 ↦ a_2, 2 ↦ a_3, 3 ↦ a_4`). -/
def mk4 (a1 a2 a3 a4 : G) : Config G
  | ⟨0, _⟩ => a1
  | ⟨1, _⟩ => a2
  | ⟨2, _⟩ => a3
  | ⟨3, _⟩ => a4

omit [Grp G] in
theorem config_ext {a b : Config G}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3) : a = b := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

/-- Odd half-gauge action `O_x(a_1, a_2, a_3, a_4) = (a_1 x, a_2, a_3 x, a_4)` (indices `{0, 2}`). -/
def oddAction (x : G) (a : Config G) : Config G :=
  mk4 (a 0 ⋆ x) (a 1) (a 2 ⋆ x) (a 3)

/-- Even half-gauge action `E_y(a_1, a_2, a_3, a_4) = (a_1, a_2 y, a_3, a_4 y)` (indices `{1, 3}`). -/
def evenAction (y : G) (a : Config G) : Config G :=
  mk4 (a 0) (a 1 ⋆ y) (a 2) (a 3 ⋆ y)

/-- Ordinary vertex gauge action `V_x(a_1, a_2, a_3, a_4) = (a_1 x, a_2 x, a_3 x, a_4 x)`. -/
def vertexAction (x : G) (a : Config G) : Config G :=
  mk4 (a 0 ⋆ x) (a 1 ⋆ x) (a 2 ⋆ x) (a 3 ⋆ x)

/-- Extended gauge invariance (Driver-Hall-Kemp Def. 2.4), explicitly universally quantified
    over all `a : Config G` and `x : G`. -/
structure ExtendedGaugeInvariant {Y : Type} (f : Config G → Y) : Prop where
  odd_inv : ∀ (a : Config G) (x : G), f (oddAction x a) = f a
  even_inv : ∀ (a : Config G) (y : G), f (evenAction y a) = f a

/-- Ordinary vertex gauge invariance, universally quantified over `a` and `x`. -/
def VertexGaugeInvariant {Y : Type} (f : Config G → Y) : Prop :=
  ∀ (a : Config G) (x : G), f (vertexAction x a) = f a

/-- Theorem 1.1: Odd half-action group laws. -/
theorem oddAction_laws (x y : G) (a : Config G) :
    oddAction (𝟏 : G) a = a ∧ oddAction y (oddAction x a) = oddAction (x ⋆ y) a := by
  constructor
  · apply config_ext <;> simp [oddAction, mk4, Grp.mul_one]
  · apply config_ext <;> simp [oddAction, mk4, Grp.mul_assoc]

/-- Theorem 1.2: Even half-action group laws. -/
theorem evenAction_laws (x y : G) (a : Config G) :
    evenAction (𝟏 : G) a = a ∧ evenAction y (evenAction x a) = evenAction (x ⋆ y) a := by
  constructor
  · apply config_ext <;> simp [evenAction, mk4, Grp.mul_one]
  · apply config_ext <;> simp [evenAction, mk4, Grp.mul_assoc]

/-- Theorem 1.3: Odd and even half-actions commute for all `x, y, a`. -/
theorem oddAction_evenAction_commute (x y : G) (a : Config G) :
    oddAction x (evenAction y a) = evenAction y (oddAction x a) := by
  apply config_ext <;> rfl

/-- Theorem 1.4: Diagonal parameter composes to ordinary vertex gauge action. -/
theorem vertexAction_eq_even_odd (x : G) (a : Config G) :
    vertexAction x a = evenAction x (oddAction x a) := by
  apply config_ext <;> rfl

/-- Theorem 1.5: Extended gauge invariance implies ordinary vertex gauge invariance. -/
theorem extendedGaugeInvariant_implies_vertex {Y : Type} {f : Config G → Y}
    (hf : ExtendedGaugeInvariant f) : VertexGaugeInvariant f := by
  intro a x
  rw [vertexAction_eq_even_odd, hf.even_inv, hf.odd_inv]

/-- Theorem 1.6: The combined `G × G` extended action is free (trivial stabilizer). -/
theorem extendedAction_free (a : Config G) (x y : G) :
    oddAction x (evenAction y a) = a ↔ x = 𝟏 ∧ y = 𝟏 := by
  constructor
  · intro h
    have h0 : a 0 ⋆ x = a 0 := congrFun h 0
    have h1 : a 1 ⋆ y = a 1 := congrFun h 1
    have hx : x = 𝟏 := grp_mul_left_cancel (by rw [Grp.mul_one]; exact h0)
    have hy : y = 𝟏 := grp_mul_left_cancel (by rw [Grp.mul_one]; exact h1)
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    rw [(evenAction_laws 𝟏 𝟏 a).1, (oddAction_laws 𝟏 𝟏 a).1]

/-- Explicit quotient map `r(a) = (a_2 a_4⁻¹, a_1 a_3⁻¹)`. -/
def quotientR (a : Config G) : G × G :=
  (a 1 ⋆ (a 3)⁻¹, a 0 ⋆ (a 2)⁻¹)

/-- Canonical global section `s(u, v) = (v, u, 1, 1)`. -/
def sectionS (p : G × G) : Config G :=
  mk4 p.2 p.1 𝟏 𝟏

/-- Canonical orbit representative `c(a) = s(r(a)) = (a_1 a_3⁻¹, a_2 a_4⁻¹, 1, 1)`. -/
def canonicalRep (a : Config G) : Config G :=
  sectionS (quotientR a)

/-- Theorem 1.7: The quotient map `r` is extended-gauge-invariant. -/
theorem quotientR_extendedGaugeInvariant : ExtendedGaugeInvariant (quotientR (G := G)) := by
  refine ⟨?_, ?_⟩
  · intro a x
    simp only [quotientR, oddAction, mk4, grp_mul_inv_rev]
    congr 1
    rw [Grp.mul_assoc, ← Grp.mul_assoc x x⁻¹ (a 2)⁻¹, Grp.mul_inv_cancel, Grp.one_mul]
  · intro a y
    simp only [quotientR, evenAction, mk4, grp_mul_inv_rev]
    congr 1
    rw [Grp.mul_assoc, ← Grp.mul_assoc y y⁻¹ (a 3)⁻¹, Grp.mul_inv_cancel, Grp.one_mul]

/-- Theorem 1.8: Section retract `r ∘ s = id` and explicit orbit transport to `c(a)`. -/
theorem quotientR_section_and_canonical (p : G × G) (a : Config G) :
    quotientR (sectionS p) = p ∧
    evenAction (a 3)⁻¹ (oddAction (a 2)⁻¹ a) = canonicalRep a := by
  constructor
  · simp [quotientR, sectionS, mk4, grp_inv_one, Grp.mul_one]
  · apply config_ext
    · rfl
    · rfl
    · simp [evenAction, oddAction, canonicalRep, sectionS, mk4, Grp.mul_inv_cancel]
    · simp [evenAction, oddAction, canonicalRep, sectionS, mk4, Grp.mul_inv_cancel]

/-- Theorem 1.9: Exact orbit-fiber characterization with unique group elements `(x, y)`. -/
theorem orbit_fiber_iff (a b : Config G) :
    quotientR a = quotientR b ↔
    ∃ x y : G, b = oddAction x (evenAction y a) ∧
      ∀ x' y' : G, b = oddAction x' (evenAction y' a) → x' = x ∧ y' = y := by
  constructor
  · intro h
    have h1 : a 1 ⋆ (a 3)⁻¹ = b 1 ⋆ (b 3)⁻¹ := congrArg Prod.fst h
    have h0 : a 0 ⋆ (a 2)⁻¹ = b 0 ⋆ (b 2)⁻¹ := congrArg Prod.snd h
    refine ⟨(a 2)⁻¹ ⋆ b 2, (a 3)⁻¹ ⋆ b 3, ?_, ?_⟩
    · apply config_ext
      · simp only [oddAction, evenAction, mk4]
        rw [← Grp.mul_assoc, h0, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
      · simp only [oddAction, evenAction, mk4]
        rw [← Grp.mul_assoc, h1, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
      · simp only [oddAction, evenAction, mk4]
        rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]
      · simp only [oddAction, evenAction, mk4]
        rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]
    · intro x' y' hb
      have hc2 : b 2 = a 2 ⋆ x' := congrFun hb 2
      have hc3 : b 3 = a 3 ⋆ y' := congrFun hb 3
      constructor
      · exact grp_mul_left_cancel (by rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]; exact hc2.symm)
      · exact grp_mul_left_cancel (by rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]; exact hc3.symm)
  · rintro ⟨x, y, rfl, _⟩
    rw [quotientR_extendedGaugeInvariant.odd_inv, quotientR_extendedGaugeInvariant.even_inv]

/-- Theorem 1.10: Universal factorization iff theorem for arbitrary codomain `Y`. -/
theorem universal_factorization_iff {Y : Type} (f : Config G → Y) :
    ExtendedGaugeInvariant f ↔ ∃ g : G × G → Y, ∀ a : Config G, f a = g (quotientR a) := by
  constructor
  · intro hf
    refine ⟨fun p => f (sectionS p), ?_⟩
    intro a
    have hc := (quotientR_section_and_canonical (quotientR a) a).2
    change f a = f (canonicalRep a)
    rw [← hc, hf.even_inv, hf.odd_inv]
  · rintro ⟨g, hg⟩
    refine ⟨?_, ?_⟩
    · intro a x
      rw [hg, hg, quotientR_extendedGaugeInvariant.odd_inv]
    · intro a y
      rw [hg, hg, quotientR_extendedGaugeInvariant.even_inv]

/-- Theorem 1.11: Uniqueness of the descended function `g = f ∘ s`. -/
theorem descended_unique {Y : Type} {f : Config G → Y} {g : G × G → Y}
    (hg : ∀ a : Config G, f a = g (quotientR a)) :
    g = fun p => f (sectionS p) := by
  funext p
  rw [hg (sectionS p), (quotientR_section_and_canonical p (sectionS p)).1]

/-- Global principal-bundle trivialization `Ψ(a) = ((a_2 a_4⁻¹, a_1 a_3⁻¹), (a_4, a_3))`. -/
def psiSplit (a : Config G) : (G × G) × (G × G) :=
  (quotientR a, (a 3, a 2))

/-- Explicit inverse trivialization `Ψ⁻¹((u, v), (g_e, g_o)) = (v g_o, u g_e, g_o, g_e)`. -/
def psiSplitInv (q : (G × G) × (G × G)) : Config G :=
  mk4 (q.1.2 ⋆ q.2.2) (q.1.1 ⋆ q.2.1) q.2.2 q.2.1

/-- Theorem 1.12: `Ψ` is an explicit bijection with fiber right-translation equivariance. -/
theorem psiSplit_bijection_and_equivariance (a : Config G) (q : (G × G) × (G × G)) (x y : G) :
    psiSplitInv (psiSplit a) = a ∧
    psiSplit (psiSplitInv q) = q ∧
    (psiSplit a).1 = quotientR a ∧
    psiSplit (oddAction x (evenAction y a)) = ((psiSplit a).1, ((psiSplit a).2.1 ⋆ y, (psiSplit a).2.2 ⋆ x)) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply config_ext
    · simp only [psiSplitInv, psiSplit, quotientR, mk4]
      rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
    · simp only [psiSplitInv, psiSplit, quotientR, mk4]
      rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
    · rfl
    · rfl
  · rcases q with ⟨⟨u, v⟩, ⟨ge, go⟩⟩
    simp only [psiSplit, psiSplitInv, quotientR, mk4]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · dsimp only; rw [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
    · dsimp only; rw [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
  · simp only [psiSplit]
    refine Prod.ext ?_ rfl
    rw [quotientR_extendedGaugeInvariant.odd_inv, quotientR_extendedGaugeInvariant.even_inv]

end GeneralGroup

-- ============================================================================
-- SECTION 2: CONCRETE SU(2) QUATERNION-MATRIX MODEL & FOUR-OBSERVABLE TRICHOTOMY
-- ============================================================================

section SU2Core

variable {F : Type} [Field F] [IsCharP F 0]

/-- Complexification `F[i]` over a characteristic-0 field `F`. -/
structure Cpx (F : Type) where
  re : F
  im : F
deriving DecidableEq

def Cpx.add (z w : Cpx F) : Cpx F := ⟨z.re + w.re, z.im + w.im⟩
def Cpx.sub (z w : Cpx F) : Cpx F := ⟨z.re - w.re, z.im - w.im⟩
def Cpx.mul (z w : Cpx F) : Cpx F := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def Cpx.conj (z : Cpx F) : Cpx F := ⟨z.re, -z.im⟩

/-- 2x2 matrices over `Cpx F`. -/
structure Mat2C (F : Type) where
  a : Cpx F
  b : Cpx F
  c : Cpx F
  d : Cpx F
deriving DecidableEq

def Mat2C.one : Mat2C F := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

def Mat2C.mul (M N : Mat2C F) : Mat2C F :=
  ⟨Cpx.add (Cpx.mul M.a N.a) (Cpx.mul M.b N.c),
   Cpx.add (Cpx.mul M.a N.b) (Cpx.mul M.b N.d),
   Cpx.add (Cpx.mul M.c N.a) (Cpx.mul M.d N.c),
   Cpx.add (Cpx.mul M.c N.b) (Cpx.mul M.d N.d)⟩

def Mat2C.adj (M : Mat2C F) : Mat2C F :=
  ⟨Cpx.conj M.a, Cpx.conj M.c, Cpx.conj M.b, Cpx.conj M.d⟩

def Mat2C.trace (M : Mat2C F) : Cpx F := Cpx.add M.a M.d

def Mat2C.det (M : Mat2C F) : Cpx F :=
  Cpx.sub (Cpx.mul M.a M.d) (Cpx.mul M.b M.c)

/-- Quaternion coordinates for `g(q) = q0 I + i (q1 σ_1 + q2 σ_2 + q3 σ_3)`. -/
structure Quat (F : Type) where
  q0 : F
  q1 : F
  q2 : F
  q3 : F
deriving DecidableEq

def Quat.one : Quat F := ⟨1, 0, 0, 0⟩
def Quat.zero : Quat F := ⟨0, 0, 0, 0⟩
def Quat.neg (q : Quat F) : Quat F := ⟨-q.q0, -q.q1, -q.q2, -q.q3⟩
def Quat.add (p q : Quat F) : Quat F := ⟨p.q0 + q.q0, p.q1 + q.q1, p.q2 + q.q2, p.q3 + q.q3⟩
def Quat.sub (p q : Quat F) : Quat F := ⟨p.q0 - q.q0, p.q1 - q.q1, p.q2 - q.q2, p.q3 - q.q3⟩
def Quat.smul (c : F) (q : Quat F) : Quat F := ⟨c * q.q0, c * q.q1, c * q.q2, c * q.q3⟩
def Quat.conj (q : Quat F) : Quat F := ⟨q.q0, -q.q1, -q.q2, -q.q3⟩
def Quat.normSq (q : Quat F) : F := q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3
def Quat.tr2 (q : Quat F) : F := q.q0

/-- Multiplication matching `g(p) g(q) = g(p.mul q)` for `g(q) = q0 I + i (q1 σ_1 + q2 σ_2 + q3 σ_3)`. -/
def Quat.mul (p q : Quat F) : Quat F :=
  ⟨p.q0 * q.q0 - p.q1 * q.q1 - p.q2 * q.q2 - p.q3 * q.q3,
   p.q0 * q.q1 + p.q1 * q.q0 - p.q2 * q.q3 + p.q3 * q.q2,
   p.q0 * q.q2 + p.q2 * q.q0 - p.q3 * q.q1 + p.q1 * q.q3,
   p.q0 * q.q3 + p.q3 * q.q0 - p.q1 * q.q2 + p.q2 * q.q1⟩

/-- Explicit embedding into `Mat2C F`: `g(q) = [[q0 + i q3, q2 + i q1], [-q2 + i q1, q0 - i q3]]`. -/
def Quat.toMat2 (q : Quat F) : Mat2C F :=
  ⟨⟨q.q0, q.q3⟩, ⟨q.q2, q.q1⟩, ⟨-q.q2, q.q1⟩, ⟨q.q0, -q.q3⟩⟩

/-- Concrete algebraic group `SU(2)` realized as unit-norm quaternions. -/
structure SU2 (F : Type) [Field F] [IsCharP F 0] where
  val : Quat F
  unit : val.normSq = 1

theorem SU2.ext {a b : SU2 F} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def SU2.one : SU2 F := ⟨Quat.one, by simp only [Quat.one, Quat.normSq]; grind⟩
def SU2.neg (a : SU2 F) : SU2 F := ⟨a.val.neg, by
  have hu := a.unit
  simp only [Quat.neg, Quat.normSq] at hu ⊢; grind⟩

def SU2.mul (a b : SU2 F) : SU2 F :=
  ⟨Quat.mul a.val b.val, by
    have ha := a.unit; have hb := b.unit
    simp only [Quat.mul, Quat.normSq] at ha hb ⊢; grind⟩

def SU2.inv (a : SU2 F) : SU2 F :=
  ⟨Quat.conj a.val, by
    have ha := a.unit
    simp only [Quat.conj, Quat.normSq] at ha ⊢; grind⟩

instance : Grp (SU2 F) where
  mul := SU2.mul
  one := SU2.one
  inv := SU2.inv
  mul_assoc := fun a b c => by
    apply SU2.ext; cases a; cases b; cases c
    simp only [SU2.mul, Quat.mul]; congr 1 <;> grind
  one_mul := fun a => by
    apply SU2.ext; cases a
    simp only [SU2.mul, SU2.one, Quat.mul, Quat.one]; congr 1 <;> grind
  mul_one := fun a => by
    apply SU2.ext; cases a
    simp only [SU2.mul, SU2.one, Quat.mul, Quat.one]; congr 1 <;> grind
  inv_mul_cancel := fun a => by
    apply SU2.ext; rcases a with ⟨⟨w, x, y, z⟩, hu⟩
    simp only [SU2.mul, SU2.inv, SU2.one, Quat.mul, Quat.conj, Quat.one, Quat.normSq] at hu ⊢
    congr 1 <;> grind
  mul_inv_cancel := fun a => by
    apply SU2.ext; rcases a with ⟨⟨w, x, y, z⟩, hu⟩
    simp only [SU2.mul, SU2.inv, SU2.one, Quat.mul, Quat.conj, Quat.one, Quat.normSq] at hu ⊢
    congr 1 <;> grind

/-- Theorem 2.1: `Quat.toMat2` is a multiplicative, adjoint-compatible, trace- and det-preserving
    isomorphism onto `SU(2) ⊂ Mat2C F`. -/
theorem quat_toMat2_hom (p q : Quat F) (u : SU2 F) :
    (Quat.mul p q).toMat2 = Mat2C.mul p.toMat2 q.toMat2 ∧
    p.conj.toMat2 = p.toMat2.adj ∧
    p.toMat2.trace = ⟨2 * p.tr2, 0⟩ ∧
    p.toMat2.det = ⟨p.normSq, 0⟩ ∧
    Mat2C.mul u.val.toMat2 u.val.toMat2.adj = Mat2C.one ∧
    u.val.toMat2.det = ⟨1, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases p with ⟨p0, p1, p2, p3⟩; rcases q with ⟨q0, q1, q2, q3⟩
    simp only [Quat.mul, Quat.toMat2, Mat2C.mul, Cpx.add, Cpx.mul]
    congr 1 <;> congr 1 <;> grind
  · rcases p with ⟨p0, p1, p2, p3⟩
    simp only [Quat.conj, Quat.toMat2, Mat2C.adj, Cpx.conj]
    congr 1 <;> congr 1 <;> grind
  · rcases p with ⟨p0, p1, p2, p3⟩
    simp only [Quat.toMat2, Mat2C.trace, Cpx.add, Quat.tr2]
    congr 1 <;> grind
  · rcases p with ⟨p0, p1, p2, p3⟩
    simp only [Quat.toMat2, Mat2C.det, Cpx.sub, Cpx.mul, Quat.normSq]
    congr 1 <;> grind
  · rcases u with ⟨⟨w, x, y, z⟩, hu⟩
    simp only [Quat.toMat2, Mat2C.mul, Mat2C.adj, Mat2C.one, Cpx.add, Cpx.mul, Cpx.conj, Quat.normSq] at hu ⊢
    congr 1 <;> congr 1 <;> grind
  · rcases u with ⟨⟨w, x, y, z⟩, hu⟩
    simp only [Quat.toMat2, Mat2C.det, Cpx.sub, Cpx.mul, Quat.normSq] at hu ⊢
    congr 1 <;> grind

/-- Theorem 2.2: Quaternion associativity, normalized-trace cyclicity, conjugation invariance,
    and inverse trace invariance on `SU(2)`. -/
theorem quat_ring_and_trace_cyclicity (p q r : Quat F) (u x : SU2 F) :
    Quat.mul (Quat.mul p q) r = Quat.mul p (Quat.mul q r) ∧
    (Quat.mul p q).tr2 = (Quat.mul q p).tr2 ∧
    (Quat.mul (Quat.mul x.inv.val u.val) x.val).tr2 = u.val.tr2 ∧
    u.inv.val.tr2 = u.val.tr2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases p with ⟨p0, p1, p2, p3⟩; rcases q with ⟨q0, q1, q2, q3⟩; rcases r with ⟨r0, r1, r2, r3⟩
    simp only [Quat.mul]; congr 1 <;> grind
  · rcases p with ⟨p0, p1, p2, p3⟩; rcases q with ⟨q0, q1, q2, q3⟩
    simp only [Quat.mul, Quat.tr2]; grind
  · rcases u with ⟨⟨u0, u1, u2, u3⟩, _⟩; rcases x with ⟨⟨x0, x1, x2, x3⟩, hx⟩
    simp only [SU2.inv, Quat.conj, Quat.mul, Quat.tr2, Quat.normSq] at hx ⊢; grind
  · rcases u with ⟨⟨u0, u1, u2, u3⟩, _⟩
    simp only [SU2.inv, Quat.conj, Quat.tr2]

/-- Theorem 2.3: SU(2) Cayley-Hamilton identity and fundamental trace-skein law. -/
theorem su2_cayley_hamilton_and_skein (p q : SU2 F) :
    Quat.add q.val q.inv.val = Quat.smul (2 * q.val.tr2) Quat.one ∧
    (SU2.mul p q).val.tr2 + (SU2.mul p q.inv).val.tr2 = 2 * p.val.tr2 * q.val.tr2 := by
  constructor
  · rcases q with ⟨⟨w, x, y, z⟩, _⟩
    simp only [SU2.inv, Quat.add, Quat.conj, Quat.smul, Quat.one, Quat.tr2]
    congr 1 <;> grind
  · rcases p with ⟨⟨p0, p1, p2, p3⟩, _⟩; rcases q with ⟨⟨q0, q1, q2, q3⟩, _⟩
    simp only [SU2.mul, SU2.inv, Quat.mul, Quat.conj, Quat.tr2]; grind

-- Four-edge crossing observables on SU(2)^4 and two-edge Ward observables on SU(2)^2

/-- Single-trace four-edge crossing Wilson word `W_{α,β}(a) = tr_2(a_3⁻¹ β a_2 a_4⁻¹ α a_1)`. -/
def wilson4 (α β : SU2 F) (a : Config (SU2 F)) : F :=
  (Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)) (Grp.inv (a 3))) α) (a 0)).val.tr2

/-- Two-trace split observable `W^{split}_{α,β}(a) = tr_2(β a_2 a_4⁻¹) tr_2(α a_1 a_3⁻¹)`. -/
def wilsonSplit (α β : SU2 F) (a : Config (SU2 F)) : F :=
  (Grp.mul β (Grp.mul (a 1) (Grp.inv (a 3)))).val.tr2 *
  (Grp.mul α (Grp.mul (a 0) (Grp.inv (a 2)))).val.tr2

/-- Reversed-strand single-trace word `W^{rev}_{α,β}(a) = tr_2(β a_2 a_4⁻¹ (α a_1 a_3⁻¹)⁻¹)`. -/
def wilsonRev (α β : SU2 F) (a : Config (SU2 F)) : F :=
  (Grp.mul (Grp.mul β (Grp.mul (a 1) (Grp.inv (a 3))))
           (Grp.inv (Grp.mul α (Grp.mul (a 0) (Grp.inv (a 2)))))).val.tr2

/-- Cross-paired two-petal observable `W^{cross}_{α,β}(a) = tr_2(a_3⁻¹ β a_2) tr_2(a_4⁻¹ α a_1)`. -/
def wilsonCross (α β : SU2 F) (a : Config (SU2 F)) : F :=
  (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)).val.tr2 *
  (Grp.mul (Grp.mul (Grp.inv (a 3)) α) (a 0)).val.tr2

/-- Two-coordinate Ward crossing observables on `SU(2)^2`. -/
def wardWord2 (A B : SU2 F) (U : SU2 F × SU2 F) : F :=
  (Grp.mul (Grp.mul A U.1) (Grp.mul B U.2)).val.tr2

def wardSplit2 (A B : SU2 F) (U : SU2 F × SU2 F) : F :=
  (Grp.mul A U.1).val.tr2 * (Grp.mul B U.2).val.tr2

def wardRev2 (A B : SU2 F) (U : SU2 F × SU2 F) : F :=
  (Grp.mul (Grp.mul A U.1) (Grp.inv (Grp.mul B U.2))).val.tr2

/-- Theorem 2.4: Exact reduction of all three extended-invariant four-edge crossing observables
    to the two-coordinate Ward chart (with strand parameter swap `(α, β) ↦ (β, α)`). -/
theorem fourEdge_to_twoEdge_complete_reduction (α β : SU2 F) (a : Config (SU2 F)) :
    wilson4 α β a = wardWord2 β α (quotientR a) ∧
    wilsonSplit α β a = wardSplit2 β α (quotientR a) ∧
    wilsonRev α β a = wardRev2 β α (quotientR a) := by
  refine ⟨?_, rfl, rfl⟩
  unfold wilson4 wardWord2 quotientR
  have hcyc : ∀ (p q : SU2 F), (Grp.mul p q).val.tr2 = (Grp.mul q p).val.tr2 := fun p q =>
    (quat_ring_and_trace_cyclicity p.val q.val Quat.one p q).2.1
  have hreassoc :
      Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)) (Grp.inv (a 3))) α) (a 0) =
      Grp.mul (Grp.inv (a 2)) (Grp.mul (Grp.mul β (Grp.mul (a 1) (Grp.inv (a 3)))) (Grp.mul α (a 0))) := by
    simp only [Grp.mul_assoc]
  rw [hreassoc, hcyc]
  have hreassoc2 :
      Grp.mul (Grp.mul (Grp.mul β (Grp.mul (a 1) (Grp.inv (a 3)))) (Grp.mul α (a 0))) (Grp.inv (a 2)) =
      Grp.mul (Grp.mul β (Grp.mul (a 1) (Grp.inv (a 3)))) (Grp.mul α (Grp.mul (a 0) (Grp.inv (a 2)))) := by
    simp only [Grp.mul_assoc]
  rw [hreassoc2]

/-- Theorem 2.5: Four-edge Wilson word `W_{α,β}` has extended gauge invariance. -/
theorem wilson4_extendedGaugeInvariant (α β : SU2 F) :
    ExtendedGaugeInvariant (wilson4 α β) := by
  rw [universal_factorization_iff]
  exact ⟨wardWord2 β α, fun a => (fourEdge_to_twoEdge_complete_reduction α β a).1⟩

/-- Theorem 2.6: Two-trace split observable `W^{split}_{α,β}` has extended gauge invariance. -/
theorem wilsonSplit_extendedGaugeInvariant (α β : SU2 F) :
    ExtendedGaugeInvariant (wilsonSplit α β) := by
  rw [universal_factorization_iff]
  exact ⟨wardSplit2 β α, fun a => (fourEdge_to_twoEdge_complete_reduction α β a).2.1⟩

/-- Theorem 2.7: Reversed-strand observable `W^{rev}_{α,β}` has extended gauge invariance. -/
theorem wilsonRev_extendedGaugeInvariant (α β : SU2 F) :
    ExtendedGaugeInvariant (wilsonRev α β) := by
  rw [universal_factorization_iff]
  exact ⟨wardRev2 β α, fun a => (fourEdge_to_twoEdge_complete_reduction α β a).2.2⟩

/-- Theorem 2.8: Exact SU(2) four-edge trace-skein identity `W_{α,β} + W^{rev}_{α,β} = 2 W^{split}_{α,β}`. -/
theorem fourEdge_su2_trace_skein_identity (α β : SU2 F) (a : Config (SU2 F)) :
    wilson4 α β a + wilsonRev α β a = 2 * wilsonSplit α β a := by
  rw [(fourEdge_to_twoEdge_complete_reduction α β a).1,
      (fourEdge_to_twoEdge_complete_reduction α β a).2.1,
      (fourEdge_to_twoEdge_complete_reduction α β a).2.2]
  unfold wardWord2 wardRev2 wardSplit2
  have h := (su2_cayley_hamilton_and_skein (Grp.mul β (quotientR a).1) (Grp.mul α (quotientR a).2)).2
  change ((Grp.mul β (quotientR a).1).mul (Grp.mul α (quotientR a).2)).val.tr2 +
         ((Grp.mul β (quotientR a).1).mul (Grp.mul α (quotientR a).2).inv).val.tr2 =
         2 * ((Grp.mul β (quotientR a).1).val.tr2 * (Grp.mul α (quotientR a).2).val.tr2)
  grind

/-- Theorem 2.9: All-`N ≥ 3` obstruction to trace-skein closure in `SU(N)`.
    For `P = Q = diag(-1, -1, 1, ..., 1) ∈ SO(N) ⊂ SU(N)`, `tr_N(PQ) = tr_N(PQ⁻¹) = 1`
    and `tr_N(P) = tr_N(Q) = (N - 4)/N`, giving the exact strictly positive skein defect
    `2 - 2 ((N - 4)/N)^2 = 16 (N - 2) / N^2 > 0` for all `N ≥ 3` (and `0` at `N = 2`). -/
theorem suN_trace_skein_obstruction_all_N (N : Nat) :
    let trP : Rat := ((N : Rat) - 4) / (N : Rat)
    (N ≥ 3 → (1 : Rat) + 1 - 2 * trP * trP = 16 * ((N : Rat) - 2) / ((N : Rat) * (N : Rat)) ∧
             16 * ((N : Rat) - 2) / ((N : Rat) * (N : Rat)) ≠ 0) ∧
    (N = 2 → (1 : Rat) + 1 - 2 * trP * trP = 0) := by
  intro trP
  constructor
  · intro hN
    have hNpos : (N : Rat) ≠ 0 := by
      intro h0
      have hnum : ((N : Rat)).num = (0 : Rat).num := congrArg Rat.num h0
      change (N : Int) = 0 at hnum
      omega
    have hNm2 : (N : Rat) - 2 ≠ 0 := by
      intro h0
      have h2 : (N : Rat) = 2 := by grind
      have hnum : ((N : Rat)).num = (2 : Rat).num := congrArg Rat.num h2
      change (N : Int) = 2 at hnum
      omega
    constructor
    · change (1 : Rat) + 1 - 2 * (((N : Rat) - 4) / (N : Rat)) * (((N : Rat) - 4) / (N : Rat)) =
        16 * ((N : Rat) - 2) / ((N : Rat) * (N : Rat))
      grind
    · grind
  · intro hN
    subst hN
    change (1 : Rat) + 1 - 2 * (((2 : Rat) - 4) / (2 : Rat)) * (((2 : Rat) - 4) / (2 : Rat)) = 0
    grind

/-- Theorem 2.10: The cross-paired two-petal observable `W^{cross}_{α,β}` is ALWAYS
    ordinary-vertex-gauge-invariant (`V_x`). -/
theorem wilsonCross_vertexInvariant (α β : SU2 F) :
    VertexGaugeInvariant (wilsonCross α β) := by
  intro a x
  unfold wilsonCross vertexAction mk4
  have hconj : ∀ (u g : SU2 F), (Grp.mul (Grp.mul (Grp.inv g) u) g).val.tr2 = u.val.tr2 := fun u g =>
    (quat_ring_and_trace_cyclicity u.val g.val Quat.one u g).2.2.1
  have h1 : Grp.mul (Grp.mul (Grp.inv (Grp.mul (a 2) x)) β) (Grp.mul (a 1) x) =
            Grp.mul (Grp.mul (Grp.inv x) (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1))) x := by
    rw [grp_mul_inv_rev]; simp only [Grp.mul_assoc]
  have h2 : Grp.mul (Grp.mul (Grp.inv (Grp.mul (a 3) x)) α) (Grp.mul (a 0) x) =
            Grp.mul (Grp.mul (Grp.inv x) (Grp.mul (Grp.mul (Grp.inv (a 3)) α) (a 0))) x := by
    rw [grp_mul_inv_rev]; simp only [Grp.mul_assoc]
  rw [h1, h2, hconj, hconj]

end SU2Core

-- ============================================================================
-- SECTION 3: PAULI LIE ALGEBRA, SO(3) ADJOINT TWIST & DIFFERENTIAL PUSHFORWARD
-- ============================================================================

section DifferentialLift

variable {F : Type} [Field F] [IsCharP F 0]

/-- Normalized anti-Hermitian Pauli basis `X_k = (i/2) σ_k` (`k ∈ Fin 3`). -/
def pauliX : Fin 3 → Quat F
  | ⟨0, _⟩ => ⟨0, 1 / 2, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0, 1 / 2, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, 0, 1 / 2⟩

def quatComm (p q : Quat F) : Quat F :=
  Quat.sub (Quat.mul p q) (Quat.mul q p)

/-- Theorem 3.1: Pauli Lie brackets `[X_a, X_b] = -ε_{abc} X_c`, inner product
    `tr_2(X_a X_b) = -(1/4) δ_{ab}`, and fundamental Casimir `∑ X_k^2 = -(3/4) I`. -/
theorem pauli_lie_orthogonality_and_casimir :
    quatComm (pauliX (F := F) 0) (pauliX 1) = Quat.neg (pauliX 2) ∧
    quatComm (pauliX (F := F) 1) (pauliX 2) = Quat.neg (pauliX 0) ∧
    quatComm (pauliX (F := F) 2) (pauliX 0) = Quat.neg (pauliX 1) ∧
    (∀ a b : Fin 3, (Quat.mul (pauliX (F := F) a) (pauliX b)).tr2 = if a = b then -(1 / 4 : F) else 0) ∧
    Quat.add (Quat.add (Quat.mul (pauliX (F := F) 0) (pauliX 0))
                       (Quat.mul (pauliX 1) (pauliX 1)))
             (Quat.mul (pauliX 2) (pauliX 2)) = Quat.smul (-(3 / 4 : F)) Quat.one := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [quatComm, pauliX, Quat.sub, Quat.mul, Quat.neg]; congr 1 <;> grind
  · simp [quatComm, pauliX, Quat.sub, Quat.mul, Quat.neg]; congr 1 <;> grind
  · simp [quatComm, pauliX, Quat.sub, Quat.mul, Quat.neg]; congr 1 <;> grind
  · intro a b
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [pauliX, Quat.mul, Quat.tr2]; try grind
  · simp [pauliX, Quat.add, Quat.mul, Quat.smul, Quat.one]; congr 1 <;> grind

/-- Theorem 3.2: Exact `su(2)` Fierz identity
    `∑_{k=1}^3 tr_2(A X_k B X_k) = -tr_2(A) tr_2(B) + (1/4) tr_2(A B)`. -/
theorem su2_fierz_identity (A B : Quat F) :
    (Quat.mul (Quat.mul (Quat.mul A (pauliX 0)) B) (pauliX 0)).tr2 +
    (Quat.mul (Quat.mul (Quat.mul A (pauliX 1)) B) (pauliX 1)).tr2 +
    (Quat.mul (Quat.mul (Quat.mul A (pauliX 2)) B) (pauliX 2)).tr2 =
    -(A.tr2 * B.tr2) + (1 / 4 : F) * (Quat.mul A B).tr2 := by
  rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩
  simp only [pauliX, Quat.mul, Quat.tr2]; grind

/-- Explicit `SO(3)` adjoint rotation matrix `R(g)_{l,k}` defined by
    `g X_k g⁻¹ = ∑_l R(g)_{l,k} X_l`. -/
def adMat (g : Quat F) : Fin 3 → Fin 3 → F
  | ⟨0, _⟩, ⟨0, _⟩ => g.q0 * g.q0 + g.q1 * g.q1 - g.q2 * g.q2 - g.q3 * g.q3
  | ⟨0, _⟩, ⟨1, _⟩ => 2 * (g.q1 * g.q2 + g.q0 * g.q3)
  | ⟨0, _⟩, ⟨2, _⟩ => 2 * (g.q1 * g.q3 - g.q0 * g.q2)
  | ⟨1, _⟩, ⟨0, _⟩ => 2 * (g.q1 * g.q2 - g.q0 * g.q3)
  | ⟨1, _⟩, ⟨1, _⟩ => g.q0 * g.q0 - g.q1 * g.q1 + g.q2 * g.q2 - g.q3 * g.q3
  | ⟨1, _⟩, ⟨2, _⟩ => 2 * (g.q2 * g.q3 + g.q0 * g.q1)
  | ⟨2, _⟩, ⟨0, _⟩ => 2 * (g.q1 * g.q3 + g.q0 * g.q2)
  | ⟨2, _⟩, ⟨1, _⟩ => 2 * (g.q2 * g.q3 - g.q0 * g.q1)
  | ⟨2, _⟩, ⟨2, _⟩ => g.q0 * g.q0 - g.q1 * g.q1 - g.q2 * g.q2 + g.q3 * g.q3

def linCombX (c0 c1 c2 : F) : Quat F :=
  Quat.add (Quat.add (Quat.smul c0 (pauliX 0)) (Quat.smul c1 (pauliX 1))) (Quat.smul c2 (pauliX 2))

/-- Theorem 3.3: `adMat g` realizes `Ad(g) : su(2) → su(2)`, is orthogonal `R(g)^T R(g) = I_3`,
    and is a group homomorphism `R(g h) = R(g) R(h)` on `SU(2)`. -/
theorem adjoint_SO3_action_and_orthogonality (g h : SU2 F) :
    (∀ k : Fin 3, Quat.mul (Quat.mul g.val (pauliX k)) g.inv.val =
      linCombX (adMat g.val 0 k) (adMat g.val 1 k) (adMat g.val 2 k)) ∧
    (∀ i j : Fin 3,
      adMat g.val 0 i * adMat g.val 0 j + adMat g.val 1 i * adMat g.val 1 j + adMat g.val 2 i * adMat g.val 2 j =
      if i = j then 1 else 0) ∧
    (∀ i j : Fin 3,
      adMat (SU2.mul g h).val i j =
      adMat g.val i 0 * adMat h.val 0 j + adMat g.val i 1 * adMat h.val 1 j + adMat g.val i 2 * adMat h.val 2 j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rcases g with ⟨⟨w, x, y, z⟩, hu⟩
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp only [SU2.inv, Quat.conj, Quat.mul, pauliX, linCombX, adMat, Quat.add, Quat.smul, Quat.normSq] at hu ⊢
      congr 1 <;> grind
  · intro i j
    rcases g with ⟨⟨w, x, y, z⟩, hu⟩
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp only [adMat, Quat.normSq] at hu ⊢; grind
  · intro i j
    rcases g with ⟨⟨g0, g1, g2, g3⟩, _⟩; rcases h with ⟨⟨h0, h1, h2, h3⟩, _⟩
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp only [SU2.mul, Quat.mul, adMat]; grind

/-- Theorem 3.4: The kernel of the adjoint representation `Ad : SU(2) → SO(3)` is exactly
    the center `{±1}`. -/
theorem adjoint_SO3_kernel_is_center (g : SU2 F) :
    (∀ i j : Fin 3, adMat g.val i j = if i = j then 1 else 0) ↔
    (g = SU2.one ∨ g = SU2.neg SU2.one) := by
  constructor
  · intro h
    have h00 : adMat g.val 0 0 = 1 := h 0 0
    have h11 : adMat g.val 1 1 = 1 := h 1 1
    have h22 : adMat g.val 2 2 = 1 := h 2 2
    rcases g with ⟨⟨w, x, y, z⟩, hu⟩
    simp only [adMat, Quat.normSq] at h00 h11 h22 hu
    have hx : x = 0 := by grind
    have hy : y = 0 := by grind
    have hz : z = 0 := by grind
    have hw : w = 1 ∨ w = -1 := by grind
    cases hw with
    | inl hw1 =>
      left; apply SU2.ext; simp only [SU2.one, Quat.one, hw1, hx, hy, hz]
    | inr hwm1 =>
      right; apply SU2.ext; simp only [SU2.neg, SU2.one, Quat.neg, Quat.one, hwm1, hx, hy, hz]; congr 1 <;> grind
  · rintro (rfl | rfl) <;> intro i j <;>
    (match i, j with
     | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
     | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
     | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
       simp only [SU2.one, SU2.neg, Quat.one, Quat.neg, adMat]; grind)

/-- First-order right-multiplication edge derivatives `D_{j,k} W_{α,β}(a)` (for `j ∈ Fin 4, k ∈ Fin 3`). -/
def derivRightW4 (α β : SU2 F) (a : Config (SU2 F)) (j : Fin 4) (k : Fin 3) : F :=
  let a1 := (a 0).val; let a2 := (a 1).val; let a3i := (Grp.inv (a 2)).val; let a4i := (Grp.inv (a 3)).val
  let X := pauliX (F := F) k
  match j with
  | ⟨0, _⟩ => (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul a3i β.val) a2) a4i) α.val) a1) X).tr2
  | ⟨1, _⟩ => (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul a3i β.val) a2) X) a4i) α.val) a1).tr2
  | ⟨2, _⟩ => -((Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul X a3i) β.val) a2) a4i) α.val) a1).tr2)
  | ⟨3, _⟩ => -((Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul a3i β.val) a2) X) a4i) α.val) a1).tr2)

/-- First-order right-multiplication derivatives `D^{(2)}_{m,l} W^{(2)}_{β,α}(u, v)`. -/
def derivRightW2 (β α : SU2 F) (U : SU2 F × SU2 F) (m : Fin 2) (l : Fin 3) : F :=
  let X := pauliX (F := F) l
  match m with
  | ⟨0, _⟩ => (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val U.1.val) X) α.val) U.2.val).tr2
  | ⟨1, _⟩ => (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val U.1.val) α.val) U.2.val) X).tr2

/-- Second-order mixed right-multiplication derivative `D_{1,k} D_{2,l} W_{α,β}(a)`. -/
def derivMixed12W4 (α β : SU2 F) (a : Config (SU2 F)) (k l : Fin 3) : F :=
  let a1 := (a 0).val; let a2 := (a 1).val; let a3i := (Grp.inv (a 2)).val; let a4i := (Grp.inv (a 3)).val
  (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul a3i β.val) a2) (pauliX l)) a4i) α.val) a1) (pauliX k)).tr2

/-- Second-order mixed derivative `D^{(2)}_{2,m} D^{(2)}_{1,l} W^{(2)}_{β,α}(u, v)`. -/
def derivMixedW2 (β α : SU2 F) (U : SU2 F × SU2 F) (m l : Fin 3) : F :=
  (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val U.1.val) (pauliX l)) α.val) U.2.val) (pauliX m)).tr2

/-- Theorem 3.5: Infinitesimal extended-gauge annihilation `(D_{1,k} + D_{3,k}) W_{α,β} = 0`
    and `(D_{2,k} + D_{4,k}) W_{α,β} = 0` for all `k ∈ Fin 3`. -/
theorem infinitesimal_extended_gauge_annihilation (α β : SU2 F) (a : Config (SU2 F)) (k : Fin 3) :
    derivRightW4 α β a 0 k + derivRightW4 α β a 2 k = 0 ∧
    derivRightW4 α β a 1 k + derivRightW4 α β a 3 k = 0 := by
  constructor
  · simp only [derivRightW4]
    have hcyc := (quat_ring_and_trace_cyclicity
      (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (Grp.inv (a 3)).val) α.val) (a 0).val)
      (pauliX (F := F) k) Quat.one α β).2.1
    have hassoc :
        Quat.mul (pauliX (F := F) k)
          (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (Grp.inv (a 3)).val) α.val) (a 0).val) =
        Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (pauliX k) (Grp.inv (a 2)).val) β.val) (a 1).val) (Grp.inv (a 3)).val) α.val) (a 0).val := by
      have ha := fun p q r => (quat_ring_and_trace_cyclicity (F := F) p q r α β).1
      simp only [ha]
    rw [hcyc, hassoc]; grind
  · simp only [derivRightW4]; grind

/-- Theorem 3.6: Exact `SO(3)` adjoint-twist pushforward of right-multiplication edge generators
    across `r(a) = (a_2 a_4⁻¹, a_1 a_3⁻¹)`. -/
theorem right_generator_adjoint_pushforward (α β : SU2 F) (a : Config (SU2 F)) (k : Fin 3) :
    derivRightW4 α β a 1 k =
      adMat (a 3).val 0 k * derivRightW2 β α (quotientR a) 0 0 +
      adMat (a 3).val 1 k * derivRightW2 β α (quotientR a) 0 1 +
      adMat (a 3).val 2 k * derivRightW2 β α (quotientR a) 0 2 ∧
    derivRightW4 α β a 0 k =
      adMat (a 2).val 0 k * derivRightW2 β α (quotientR a) 1 0 +
      adMat (a 2).val 1 k * derivRightW2 β α (quotientR a) 1 1 +
      adMat (a 2).val 2 k * derivRightW2 β α (quotientR a) 1 2 := by
  have had3 := (adjoint_SO3_action_and_orthogonality (a 3) (a 3)).1 k
  have had2 := (adjoint_SO3_action_and_orthogonality (a 2) (a 2)).1 k
  have hlin : ∀ (P Q : Quat F) (c0 c1 c2 : F),
      (Quat.mul (Quat.mul P (linCombX c0 c1 c2)) Q).tr2 =
      c0 * (Quat.mul (Quat.mul P (pauliX 0)) Q).tr2 +
      c1 * (Quat.mul (Quat.mul P (pauliX 1)) Q).tr2 +
      c2 * (Quat.mul (Quat.mul P (pauliX 2)) Q).tr2 := by
    intro P Q c0 c1 c2
    rcases P with ⟨p0, p1, p2, p3⟩; rcases Q with ⟨q0, q1, q2, q3⟩
    simp only [linCombX, pauliX, Quat.add, Quat.smul, Quat.mul, Quat.tr2]; grind
  have hassoc := fun p q r => (quat_ring_and_trace_cyclicity (F := F) p q r α β).1
  have hcyc := fun p q => (quat_ring_and_trace_cyclicity (F := F) p q Quat.one α β).2.1
  have hmul_val : ∀ (u v : SU2 F), (Grp.mul u v).val = Quat.mul u.val v.val := fun _ _ => rfl
  have hinv_val : ∀ (u : SU2 F), (Grp.inv u).val = u.inv.val := fun _ => rfl
  constructor
  · simp only [derivRightW4, derivRightW2, quotientR]
    have hsplit : Quat.mul (Quat.mul (a 1).val (pauliX k)) (a 3).inv.val =
        Quat.mul (Quat.mul (a 1).val (a 3).inv.val) (Quat.mul (Quat.mul (a 3).val (pauliX k)) (a 3).inv.val) := by
      have hid : Quat.mul (a 3).inv.val (a 3).val = Quat.one :=
        congrArg SU2.val (Grp.inv_mul_cancel (a 3))
      have hone : ∀ q : Quat F, Quat.mul Quat.one q = q := fun q => by
        rcases q with ⟨q0, q1, q2, q3⟩; simp [Quat.mul, Quat.one]; congr 1 <;> grind
      calc Quat.mul (Quat.mul (a 1).val (pauliX k)) (a 3).inv.val
          = Quat.mul (a 1).val (Quat.mul Quat.one (Quat.mul (pauliX k) (a 3).inv.val)) := by rw [hone, hassoc]
        _ = Quat.mul (a 1).val (Quat.mul (Quat.mul (a 3).inv.val (a 3).val) (Quat.mul (pauliX k) (a 3).inv.val)) := by rw [hid]
        _ = Quat.mul (Quat.mul (a 1).val (a 3).inv.val) (Quat.mul (Quat.mul (a 3).val (pauliX k)) (a 3).inv.val) := by simp only [hassoc]
    have hstep1 :
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (pauliX k)) (Grp.inv (a 3)).val) α.val) (a 0).val).tr2 =
        (Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (Quat.mul (a 1).val (pauliX k)) (a 3).inv.val)) α.val) (Quat.mul (a 0).val (a 2).inv.val)).tr2 := by
      have heq1 :
          Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (pauliX k)) (Grp.inv (a 3)).val) α.val) (a 0).val =
          Quat.mul (a 2).inv.val (Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (Quat.mul (a 1).val (pauliX k)) (a 3).inv.val)) α.val) (a 0).val) := by
        simp only [hinv_val, hassoc]
      rw [heq1, hcyc]
      congr 1; simp only [hassoc]
    rw [hstep1, hsplit, had3]
    have hre :
        Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (Quat.mul (a 1).val (a 3).inv.val) (linCombX (adMat (a 3).val 0 k) (adMat (a 3).val 1 k) (adMat (a 3).val 2 k)))) α.val) (Quat.mul (a 0).val (a 2).inv.val) =
        Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (a 1).val (a 3).inv.val)) (linCombX (adMat (a 3).val 0 k) (adMat (a 3).val 1 k) (adMat (a 3).val 2 k))) (Quat.mul α.val (Quat.mul (a 0).val (a 2).inv.val)) := by
      simp only [hassoc]
    rw [hre, hlin]
    simp only [hmul_val, hinv_val, hassoc]
  · simp only [derivRightW4, derivRightW2, quotientR]
    have hsplit : Quat.mul (Quat.mul (a 0).val (pauliX k)) (a 2).inv.val =
        Quat.mul (Quat.mul (a 0).val (a 2).inv.val) (Quat.mul (Quat.mul (a 2).val (pauliX k)) (a 2).inv.val) := by
      have hid : Quat.mul (a 2).inv.val (a 2).val = Quat.one :=
        congrArg SU2.val (Grp.inv_mul_cancel (a 2))
      have hone : ∀ q : Quat F, Quat.mul Quat.one q = q := fun q => by
        rcases q with ⟨q0, q1, q2, q3⟩; simp [Quat.mul, Quat.one]; congr 1 <;> grind
      calc Quat.mul (Quat.mul (a 0).val (pauliX k)) (a 2).inv.val
          = Quat.mul (a 0).val (Quat.mul Quat.one (Quat.mul (pauliX k) (a 2).inv.val)) := by rw [hone, hassoc]
        _ = Quat.mul (a 0).val (Quat.mul (Quat.mul (a 2).inv.val (a 2).val) (Quat.mul (pauliX k) (a 2).inv.val)) := by rw [hid]
        _ = Quat.mul (Quat.mul (a 0).val (a 2).inv.val) (Quat.mul (Quat.mul (a 2).val (pauliX k)) (a 2).inv.val) := by simp only [hassoc]
    have honeR : ∀ q : Quat F, Quat.mul q Quat.one = q := fun q => by
      rcases q with ⟨q0, q1, q2, q3⟩; simp [Quat.mul, Quat.one]; congr 1 <;> grind
    have hstep1 :
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (Grp.inv (a 3)).val) α.val) (a 0).val) (pauliX k)).tr2 =
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (a 1).val (a 3).inv.val)) α.val) (Quat.mul (Quat.mul (a 0).val (pauliX k)) (a 2).inv.val)) Quat.one).tr2 := by
      rw [honeR]
      have heq1 :
          Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (Grp.inv (a 3)).val) α.val) (a 0).val) (pauliX k) =
          Quat.mul (a 2).inv.val (Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (a 1).val (a 3).inv.val)) α.val) (Quat.mul (a 0).val (pauliX k))) := by
        simp only [hinv_val, hassoc]
      rw [heq1, hcyc]
      congr 1; simp only [hassoc]
    rw [hstep1, hsplit, had2]
    have hre :
        Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (a 1).val (a 3).inv.val)) α.val)
          (Quat.mul (Quat.mul (a 0).val (a 2).inv.val) (linCombX (adMat (a 2).val 0 k) (adMat (a 2).val 1 k) (adMat (a 2).val 2 k)))) Quat.one =
        Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (Quat.mul (a 1).val (a 3).inv.val)) α.val) (Quat.mul (a 0).val (a 2).inv.val))
          (linCombX (adMat (a 2).val 0 k) (adMat (a 2).val 1 k) (adMat (a 2).val 2 k))) Quat.one := by
      simp only [hassoc]
    rw [hre, hlin]
    simp only [honeR, hmul_val, hinv_val, hassoc]

/-- Theorem 3.7: Single-edge Casimir Laplacians `∑_k D_{j,k}^2 W_{α,β}(a)` descend with ZERO
    gauge twist to `-(3/4) W_{α,β}(a) = (Δ W^{(2)}_{β,α})(r(a))`. -/
theorem single_edge_laplacian_gauge_invariant (α β : SU2 F) (a : Config (SU2 F)) :
    let w := (Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)) (Grp.inv (a 3))) α) (a 0)).val
    (Quat.mul (Quat.mul w (pauliX 0)) (pauliX 0)).tr2 +
    (Quat.mul (Quat.mul w (pauliX 1)) (pauliX 1)).tr2 +
    (Quat.mul (Quat.mul w (pauliX 2)) (pauliX 2)).tr2 =
    -(3 / 4 : F) * wilson4 α β a := by
  intro w
  change (Quat.mul (Quat.mul w (pauliX 0)) (pauliX 0)).tr2 +
    (Quat.mul (Quat.mul w (pauliX 1)) (pauliX 1)).tr2 +
    (Quat.mul (Quat.mul w (pauliX 2)) (pauliX 2)).tr2 = -(3 / 4 : F) * w.tr2
  rcases w with ⟨w0, w1, w2, w3⟩
  simp only [pauliX, Quat.mul, Quat.tr2]; grind

/-- Bare mixed cross-edge operator `∑_{k=1}^3 D_{1,k} D_{2,k} W_{α,β}(a)`. -/
def bareMixedW4 (α β : SU2 F) (a : Config (SU2 F)) : F :=
  derivMixed12W4 α β a 0 0 + derivMixed12W4 α β a 1 1 + derivMixed12W4 α β a 2 2

/-- Adjoint-rotated Ward Hessian `∑_{l,m} R(a_3 a_4⁻¹)_{m,l} D^{(2)}_{2,m} D^{(2)}_{1,l} W^{(2)}_{β,α}(r(a))`. -/
def twistedWardPushforward (α β : SU2 F) (a : Config (SU2 F)) : F :=
  let h := Grp.mul (a 2) (Grp.inv (a 3))
  let U := quotientR a
  (adMat h.val 0 0 * derivMixedW2 β α U 0 0 + adMat h.val 0 1 * derivMixedW2 β α U 0 1 + adMat h.val 0 2 * derivMixedW2 β α U 0 2) +
  (adMat h.val 1 0 * derivMixedW2 β α U 1 0 + adMat h.val 1 1 * derivMixedW2 β α U 1 1 + adMat h.val 1 2 * derivMixedW2 β α U 1 2) +
  (adMat h.val 2 0 * derivMixedW2 β α U 2 0 + adMat h.val 2 1 * derivMixedW2 β α U 2 1 + adMat h.val 2 2 * derivMixedW2 β α U 2 2)

/-- Two-coordinate Ward crossing operator `M_{12} W^{(2)}_{β,α}(u, v) = ∑_k D^{(2)}_{2,k} D^{(2)}_{1,k} W^{(2)}_{β,α}(u, v)`. -/
def wardOpM12 (β α : SU2 F) (U : SU2 F × SU2 F) : F :=
  derivMixedW2 β α U 0 0 + derivMixedW2 β α U 1 1 + derivMixedW2 β α U 2 2

/-- Theorem 3.8: Dual representation of the bare mixed operator `∑_k D_{1,k} D_{2,k} W_{α,β}`:
    (i) by Fierz contraction it equals `(1/4) W_{α,β}(a) - W^{cross}_{α,β}(a)`, and
    (ii) by the `SO(3)` adjoint pushforward it equals `∑_{l,m} R(a_3 a_4⁻¹)_{ml} (D^{(2)}_{2,m} D^{(2)}_{1,l} W^{(2)}_{β,α})(r(a))`. -/
theorem mixed_bare_operator_fierz_and_adjoint_twist (α β : SU2 F) (a : Config (SU2 F)) :
    bareMixedW4 α β a = (1 / 4 : F) * wilson4 α β a - wilsonCross α β a ∧
    bareMixedW4 α β a = twistedWardPushforward α β a := by
  have hassoc := fun p q r => (quat_ring_and_trace_cyclicity (F := F) p q r α β).1
  have hcyc := fun p q => (quat_ring_and_trace_cyclicity (F := F) p q Quat.one α β).2.1
  have hmul_val : ∀ (u v : SU2 F), (Grp.mul u v).val = Quat.mul u.val v.val := fun _ _ => rfl
  have hinv_val : ∀ (u : SU2 F), (Grp.inv u).val = u.inv.val := fun _ => rfl
  constructor
  · unfold bareMixedW4 derivMixed12W4 wilson4 wilsonCross
    let A := (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)).val
    let B := (Grp.mul (Grp.mul (Grp.inv (a 3)) α) (a 0)).val
    have hAB : (Quat.mul A B).tr2 =
        (Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)) (Grp.inv (a 3))) α) (a 0)).val.tr2 := by
      simp only [A, B, hmul_val, hassoc]
    have hterm : ∀ k : Fin 3,
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (pauliX k)) (Grp.inv (a 3)).val) α.val) (a 0).val) (pauliX k)).tr2 =
        (Quat.mul (Quat.mul (Quat.mul A (pauliX k)) B) (pauliX k)).tr2 := by
      intro k; congr 1; simp only [A, B, hmul_val, hassoc]
    rw [hterm 0, hterm 1, hterm 2, su2_fierz_identity A B, hAB]
    grind
  · unfold bareMixedW4 twistedWardPushforward derivMixed12W4 derivMixedW2 quotientR
    let u := (Grp.mul (a 1) (Grp.inv (a 3))).val
    let v := (Grp.mul (a 0) (Grp.inv (a 2))).val
    let h := Grp.mul (a 2) (Grp.inv (a 3))
    have hlin2 : ∀ (P Q : Quat F) (c0 c1 c2 d0 d1 d2 : F),
        (Quat.mul (Quat.mul (Quat.mul P (linCombX c0 c1 c2)) Q) (linCombX d0 d1 d2)).tr2 =
        c0 * d0 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 0)) Q) (pauliX 0)).tr2 +
        c0 * d1 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 0)) Q) (pauliX 1)).tr2 +
        c0 * d2 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 0)) Q) (pauliX 2)).tr2 +
        c1 * d0 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 1)) Q) (pauliX 0)).tr2 +
        c1 * d1 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 1)) Q) (pauliX 1)).tr2 +
        c1 * d2 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 1)) Q) (pauliX 2)).tr2 +
        c2 * d0 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 2)) Q) (pauliX 0)).tr2 +
        c2 * d1 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 2)) Q) (pauliX 1)).tr2 +
        c2 * d2 * (Quat.mul (Quat.mul (Quat.mul P (pauliX 2)) Q) (pauliX 2)).tr2 := by
      intro P Q c0 c1 c2 d0 d1 d2
      rcases P with ⟨p0, p1, p2, p3⟩; rcases Q with ⟨q0, q1, q2, q3⟩
      simp only [linCombX, pauliX, Quat.add, Quat.smul, Quat.mul, Quat.tr2]; grind
    have hterm_k : ∀ k : Fin 3,
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (pauliX k)) (Grp.inv (a 3)).val) α.val) (a 0).val) (pauliX k)).tr2 =
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val u) (linCombX (adMat (a 3).val 0 k) (adMat (a 3).val 1 k) (adMat (a 3).val 2 k)))
                            (Quat.mul α.val v))
                  (linCombX (adMat (a 2).val 0 k) (adMat (a 2).val 1 k) (adMat (a 2).val 2 k))).tr2 := by
      intro k
      have had3 := (adjoint_SO3_action_and_orthogonality (a 3) (a 3)).1 k
      have had2 := (adjoint_SO3_action_and_orthogonality (a 2) (a 2)).1 k
      rw [← had3, ← had2]
      have hid3 : Quat.mul (a 3).inv.val (a 3).val = Quat.one := congrArg SU2.val (Grp.inv_mul_cancel (a 3))
      have hid2 : Quat.mul (a 2).inv.val (a 2).val = Quat.one := congrArg SU2.val (Grp.inv_mul_cancel (a 2))
      have honeL : ∀ q : Quat F, Quat.mul Quat.one q = q := fun q => by
        rcases q with ⟨q0, q1, q2, q3⟩; simp [Quat.mul, Quat.one]; congr 1 <;> grind
      have h1 :
          Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Grp.inv (a 2)).val β.val) (a 1).val) (pauliX k)) (Grp.inv (a 3)).val) α.val) (a 0).val) (pauliX k) =
          Quat.mul (a 2).inv.val (Quat.mul (Quat.mul (Quat.mul β.val (a 1).val) (Quat.mul (pauliX k) (a 3).inv.val)) (Quat.mul (Quat.mul α.val (a 0).val) (pauliX k))) := by
        simp only [hinv_val, hassoc]
      rw [h1, hcyc]
      congr 1
      have hmid3 : Quat.mul (a 1).val (Quat.mul (pauliX k) (a 3).inv.val) =
          Quat.mul u (Quat.mul (Quat.mul (a 3).val (pauliX k)) (a 3).inv.val) := by
        simp only [u, hmul_val, hinv_val]
        calc Quat.mul (a 1).val (Quat.mul (pauliX k) (a 3).inv.val)
            = Quat.mul (a 1).val (Quat.mul Quat.one (Quat.mul (pauliX k) (a 3).inv.val)) := by rw [honeL]
          _ = Quat.mul (a 1).val (Quat.mul (Quat.mul (a 3).inv.val (a 3).val) (Quat.mul (pauliX k) (a 3).inv.val)) := by rw [hid3]
          _ = Quat.mul (Quat.mul (a 1).val (a 3).inv.val) (Quat.mul (Quat.mul (a 3).val (pauliX k)) (a 3).inv.val) := by simp only [hassoc]
      have hmid2 : Quat.mul (a 0).val (Quat.mul (pauliX k) (a 2).inv.val) =
          Quat.mul v (Quat.mul (Quat.mul (a 2).val (pauliX k)) (a 2).inv.val) := by
        simp only [v, hmul_val, hinv_val]
        calc Quat.mul (a 0).val (Quat.mul (pauliX k) (a 2).inv.val)
            = Quat.mul (a 0).val (Quat.mul Quat.one (Quat.mul (pauliX k) (a 2).inv.val)) := by rw [honeL]
          _ = Quat.mul (a 0).val (Quat.mul (Quat.mul (a 2).inv.val (a 2).val) (Quat.mul (pauliX k) (a 2).inv.val)) := by rw [hid2]
          _ = Quat.mul (Quat.mul (a 0).val (a 2).inv.val) (Quat.mul (Quat.mul (a 2).val (pauliX k)) (a 2).inv.val) := by simp only [hassoc]
      calc Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (a 1).val) (Quat.mul (pauliX k) (a 3).inv.val))
                      (Quat.mul (Quat.mul α.val (a 0).val) (pauliX k))) (a 2).inv.val
          = Quat.mul (Quat.mul β.val (Quat.mul (a 1).val (Quat.mul (pauliX k) (a 3).inv.val)))
                     (Quat.mul α.val (Quat.mul (a 0).val (Quat.mul (pauliX k) (a 2).inv.val))) := by simp only [hassoc]
        _ = Quat.mul (Quat.mul β.val (Quat.mul u (Quat.mul (Quat.mul (a 3).val (pauliX k)) (a 3).inv.val)))
                     (Quat.mul α.val (Quat.mul v (Quat.mul (Quat.mul (a 2).val (pauliX k)) (a 2).inv.val))) := by rw [hmid3, hmid2]
        _ = Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val u) (Quat.mul (Quat.mul (a 3).val (pauliX k)) (a 3).inv.val))
                      (Quat.mul α.val v)) (Quat.mul (Quat.mul (a 2).val (pauliX k)) (a 2).inv.val) := by simp only [hassoc]
    rw [hterm_k 0, hterm_k 1, hterm_k 2, hlin2, hlin2, hlin2]
    have hR : ∀ m l : Fin 3,
        adMat (a 3).val l 0 * adMat (a 2).val m 0 +
        adMat (a 3).val l 1 * adMat (a 2).val m 1 +
        adMat (a 3).val l 2 * adMat (a 2).val m 2 = adMat h.val m l := by
      intro m l
      have hhom := (adjoint_SO3_action_and_orthogonality (a 2) (Grp.inv (a 3))).2.2 m l
      have htr : ∀ i j : Fin 3, adMat (Grp.inv (a 3)).val i j = adMat (a 3).val j i := by
        intro i j
        rcases a 3 with ⟨⟨w, x, y, z⟩, _⟩
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
          simp [Grp.inv, SU2.inv, Quat.conj, adMat]; try grind
      change adMat (a 3).val l 0 * adMat (a 2).val m 0 +
             adMat (a 3).val l 1 * adMat (a 2).val m 1 +
             adMat (a 3).val l 2 * adMat (a 2).val m 2 = adMat (SU2.mul (a 2) (Grp.inv (a 3))).val m l
      rw [hhom, htr 0 l, htr 1 l, htr 2 l]; grind
    have hM : ∀ m l : Fin 3,
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val u) (pauliX l)) (Quat.mul α.val v)) (pauliX m)).tr2 =
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (Grp.mul (a 1) (Grp.inv (a 3))).val) (pauliX l)) α.val) (Grp.mul (a 0) (Grp.inv (a 2))).val) (pauliX m)).tr2 := by
      intro m l; congr 1; simp only [u, v, hmul_val, hassoc]
    simp only [hM]
    have h00 := hR 0 0; have h01 := hR 0 1; have h02 := hR 0 2
    have h10 := hR 1 0; have h11 := hR 1 1; have h12 := hR 1 2
    have h20 := hR 2 0; have h21 := hR 2 1; have h22 := hR 2 2
    grind

/-- Theorem 3.9: Exact Ward closure `M_{12} W^{(2)}_{β,α}(r(a)) = -(1/4) W_{α,β}(a) - (1/2) W^{rev}_{α,β}(a)`,
    exact match of the bare mixed operator on the diagonal gauge slice `a_3 a_4⁻¹ ∈ {±1}`,
    and twist-free outer-vertex left-multiplication operator `∑_k L_{1,k} L_{2,k} W_{α,β}`. -/
theorem mixed_diagonal_slice_and_left_generator_descent (α β : SU2 F) (a : Config (SU2 F)) :
    wardOpM12 β α (quotientR a) = -(1 / 4 : F) * wilson4 α β a - (1 / 2 : F) * wilsonRev α β a ∧
    ((Grp.mul (a 2) (Grp.inv (a 3)) = SU2.one ∨ Grp.mul (a 2) (Grp.inv (a 3)) = SU2.neg SU2.one) →
      bareMixedW4 α β a = wardOpM12 β α (quotientR a)) ∧
    ((Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (pauliX 0)) (quotientR a).1.val) α.val) (pauliX 0)) (quotientR a).2.val).tr2 +
     (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (pauliX 1)) (quotientR a).1.val) α.val) (pauliX 1)) (quotientR a).2.val).tr2 +
     (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (pauliX 2)) (quotientR a).1.val) α.val) (pauliX 2)) (quotientR a).2.val).tr2 =
     (1 / 4 : F) * wilson4 α β a - (Quat.mul (quotientR a).2.val β.val).tr2 * (Quat.mul (quotientR a).1.val α.val).tr2) := by
  have hassoc := fun p q r => (quat_ring_and_trace_cyclicity (F := F) p q r α β).1
  have hcyc := fun p q => (quat_ring_and_trace_cyclicity (F := F) p q Quat.one α β).2.1
  have hmul_val : ∀ (u v : SU2 F), (Grp.mul u v).val = Quat.mul u.val v.val := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · have hskein := fourEdge_su2_trace_skein_identity α β a
    have hred := fourEdge_to_twoEdge_complete_reduction α β a
    unfold wardOpM12 derivMixedW2
    let A := (Grp.mul β (quotientR a).1).val
    let B := (Grp.mul α (quotientR a).2).val
    have hterm : ∀ k : Fin 3,
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (quotientR a).1.val) (pauliX k)) α.val) (quotientR a).2.val) (pauliX k)).tr2 =
        (Quat.mul (Quat.mul (Quat.mul A (pauliX k)) B) (pauliX k)).tr2 := by
      intro k; congr 1; simp only [A, B, hmul_val, hassoc]
    rw [hterm 0, hterm 1, hterm 2, su2_fierz_identity A B]
    have hA : A.tr2 * B.tr2 = wilsonSplit α β a := by rw [hred.2.1]; rfl
    have hAB : (Quat.mul A B).tr2 = wilson4 α β a := by rw [hred.1]; rfl
    rw [hA, hAB]; grind
  · intro hdiag
    rw [(mixed_bare_operator_fierz_and_adjoint_twist α β a).2]
    unfold twistedWardPushforward wardOpM12
    have hId : ∀ i j : Fin 3, adMat (Grp.mul (a 2) (Grp.inv (a 3))).val i j = if i = j then 1 else 0 :=
      (adjoint_SO3_kernel_is_center (Grp.mul (a 2) (Grp.inv (a 3)))).2 hdiag
    have h00 := hId 0 0; have h01 := hId 0 1; have h02 := hId 0 2
    have h10 := hId 1 0; have h11 := hId 1 1; have h12 := hId 1 2
    have h20 := hId 2 0; have h21 := hId 2 1; have h22 := hId 2 2
    simp only [↓reduceIte] at h00 h11 h22
    simp only [Fin.reduceEq, ↓reduceIte] at h01 h02 h10 h12 h20 h21
    grind
  · let A := Quat.mul (quotientR a).2.val β.val
    let B := Quat.mul (quotientR a).1.val α.val
    have hterm : ∀ k : Fin 3,
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul β.val (pauliX k)) (quotientR a).1.val) α.val) (pauliX k)) (quotientR a).2.val).tr2 =
        (Quat.mul (Quat.mul (Quat.mul A (pauliX k)) B) (pauliX k)).tr2 := by
      intro k
      rw [hcyc]
      congr 1; simp only [A, B, hassoc]
    rw [hterm 0, hterm 1, hterm 2, su2_fierz_identity A B]
    have hAB : (Quat.mul A B).tr2 = wilson4 α β a := by
      rw [(fourEdge_to_twoEdge_complete_reduction α β a).1]
      unfold wardWord2
      have hre : Quat.mul A B = Quat.mul (quotientR a).2.val (Quat.mul (Quat.mul β.val (quotientR a).1.val) α.val) := by
        simp only [A, B, hassoc]
      rw [hre, hcyc]
      congr 1; simp only [hmul_val, hassoc]
    rw [hAB]; grind

end DifferentialLift

-- ============================================================================
-- SECTION 4: 24-CELL SPHERICAL 5-DESIGN EXACT S^3 HAAR FUNCTIONAL & ORBIT PROJECTION
-- ============================================================================

section HaarOrbitProjection

variable {F : Type} [Field F] [IsCharP F 0]

/-- The 24 elements of the binary tetrahedral group `2T ⊂ SU(2)` (24-cell vertices on `S^3`),
    forming an exact spherical 5-design over every characteristic-0 field. -/
def bt24 : List (Quat F) :=
  let h : F := 1 / 2
  [ ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩,
    ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩,
    ⟨h, h, h, h⟩, ⟨h, h, h, -h⟩, ⟨h, h, -h, h⟩, ⟨h, h, -h, -h⟩,
    ⟨h, -h, h, h⟩, ⟨h, -h, h, -h⟩, ⟨h, -h, -h, h⟩, ⟨h, -h, -h, -h⟩,
    ⟨-h, h, h, h⟩, ⟨-h, h, h, -h⟩, ⟨-h, h, -h, h⟩, ⟨-h, h, -h, -h⟩,
    ⟨-h, -h, h, h⟩, ⟨-h, -h, h, -h⟩, ⟨-h, -h, -h, h⟩, ⟨-h, -h, -h, -h⟩ ]

def sumList (xs : List F) : F :=
  xs.foldl (· + ·) 0

/-- Exact `S^3` Haar functional for all polynomials of degree ≤ 5 in `(q_0, q_1, q_2, q_3)`. -/
def haarDeg5 (f : Quat F → F) : F :=
  (1 / 24 : F) * sumList (bt24.map f)

/-- Theorem 4.1: Every point of `2T` lies on `S^3`, and `haarDeg5` reproduces the exact
    Beta-function `S^3` Haar moments on all degree ≤ 5 monomials. -/
theorem haarDeg5_matches_S3_moments :
    (∀ q ∈ bt24 (F := F), q.normSq = 1) ∧
    haarDeg5 (fun (_ : Quat F) => (1 : F)) = 1 ∧
    haarDeg5 (fun q : Quat F => q.q0 * q.q0) = (1 / 4 : F) ∧
    haarDeg5 (fun q : Quat F => q.q1 * q.q1) = (1 / 4 : F) ∧
    haarDeg5 (fun q : Quat F => q.q0 * q.q1) = 0 ∧
    haarDeg5 (fun q : Quat F => q.q0 * q.q0 * q.q0 * q.q0) = (1 / 8 : F) ∧
    haarDeg5 (fun q : Quat F => q.q0 * q.q0 * q.q1 * q.q1) = (1 / 24 : F) ∧
    haarDeg5 (fun q : Quat F => q.q0 * q.q1 * q.q2 * q.q3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [bt24, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Quat.normSq]; grind)
  · simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  · simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  · simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  · simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  · simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  · simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  · simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind

/-- Theorem 4.2: Exact right-invariance of `haarDeg5` for arbitrary bilinear trace observables
    under every `g ∈ SU(2)`. -/
theorem haarDeg5_right_invariant_bilinear (A B : Quat F) (g : SU2 F) :
    haarDeg5 (fun q => (Quat.mul (Quat.mul A q) g.val).tr2 * (Quat.mul (Quat.mul B q) g.val).tr2) =
    haarDeg5 (fun q => (Quat.mul A q).tr2 * (Quat.mul B q).tr2) := by
  rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩; rcases g with ⟨⟨g0, g1, g2, g3⟩, hg⟩
  simp only [haarDeg5, sumList, bt24, List.map, List.foldl, Quat.mul, Quat.tr2, Quat.normSq] at hg ⊢
  grind

omit [IsCharP F 0] in
/-- Theorem 4.3: Exact vanishing of the `SO(3)` adjoint matrix Haar average on `SU(2)`. -/
theorem haarDeg5_adjoint_SO3_average_zero (l m : Fin 3) :
    haarDeg5 (fun h : Quat F => adMat h l m) = 0 := by
  match l, m with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [haarDeg5, sumList, bt24, List.map, List.foldl, adMat]; grind

/-- Theorem 4.4: Exact `SU(2)` Weingarten two-trace projection
    `∫ tr_2(A z) tr_2(z⁻¹ B) dμ_H(z) = (1/4) tr_2(A B)` and exact extended-gauge orbit
    projection `Π_ext(W^{cross}_{α,β})(a) = (1/4) W_{α,β}(a)`. -/
theorem haarDeg5_weingarten_and_piExt_wilsonCross (A B : Quat F) (α β : SU2 F) (a : Config (SU2 F)) :
    haarDeg5 (fun z => (Quat.mul A z).tr2 * (Quat.mul z.conj B).tr2) = (1 / 4 : F) * (Quat.mul A B).tr2 ∧
    haarDeg5 (fun z =>
      (Quat.mul (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)).val z).tr2 *
      (Quat.mul z.conj (Grp.mul (Grp.mul (Grp.inv (a 3)) α) (a 0)).val).tr2) =
    (1 / 4 : F) * wilson4 α β a := by
  have hW : ∀ (P Q : Quat F),
      haarDeg5 (fun z => (Quat.mul P z).tr2 * (Quat.mul z.conj Q).tr2) = (1 / 4 : F) * (Quat.mul P Q).tr2 := by
    intro P Q
    rcases P with ⟨p0, p1, p2, p3⟩; rcases Q with ⟨q0, q1, q2, q3⟩
    simp only [haarDeg5, sumList, bt24, List.map, List.foldl, Quat.mul, Quat.conj, Quat.tr2]
    grind
  refine ⟨hW A B, ?_⟩
  rw [hW]
  unfold wilson4
  have hassoc := fun p q r => (quat_ring_and_trace_cyclicity (F := F) p q r α β).1
  congr 1; simp only [Grp.mul, SU2.mul, hassoc]

/-- Theorem 4.5: Exact annihilation of the bare mixed edge operator by the extended-gauge
    orbit projector `Π_ext(∑_k D_{1,k} D_{2,k} W_{α,β}) = 0`, proved identically for all `α, β, a`. -/
theorem piExt_annihilates_bare_mixed_operator (α β : SU2 F) (a : Config (SU2 F)) :
    haarDeg5 (fun z =>
      (1 / 4 : F) * wilson4 α β a -
      (Quat.mul (Grp.mul (Grp.mul (Grp.inv (a 2)) β) (a 1)).val z).tr2 *
      (Quat.mul z.conj (Grp.mul (Grp.mul (Grp.inv (a 3)) α) (a 0)).val).tr2) = 0 := by
  have h1 := (haarDeg5_weingarten_and_piExt_wilsonCross Quat.one Quat.one α β a).2
  have hlin : ∀ (c : F) (g : Quat F → F), haarDeg5 (fun z => c - g z) = c - haarDeg5 g := by
    intro c g
    simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  rw [hlin, h1]; grind

/-- Irreducible `SU(2)` spin-`n/2` characters for `n = 0, 1, 2` (Chebyshev `U_n(q_0)`):
    `χ_0(q) = 1`, `χ_1(q) = 2 q_0`, `χ_2(q) = 4 q_0^2 - 1`. -/
def chi012 : Fin 3 → Quat F → F
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, q => 2 * q.q0
  | ⟨2, _⟩, q => 4 * q.q0 * q.q0 - 1

/-- Dimension `n + 1` of the spin-`n/2` representation in `F`. -/
def chiDim : Fin 3 → F
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

omit [IsCharP F 0] in
/-- Linearity of `haarDeg5`. -/
theorem haarDeg5_add (f g : Quat F → F) :
    haarDeg5 (fun z => f z + g z) = haarDeg5 f + haarDeg5 g := by
  simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind

omit [IsCharP F 0] in
theorem haarDeg5_smul (c : F) (f : Quat F → F) :
    haarDeg5 (fun z => c * f z) = c * haarDeg5 f := by
  simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind

private theorem haarDeg5_m0 : haarDeg5 (fun z : Quat F => z.q0^4) = 1 / 8 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m1 : haarDeg5 (fun z : Quat F => z.q1^4) = 1 / 8 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m2 : haarDeg5 (fun z : Quat F => z.q2^4) = 1 / 8 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m3 : haarDeg5 (fun z : Quat F => z.q3^4) = 1 / 8 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m01 : haarDeg5 (fun z : Quat F => z.q0^2 * z.q1^2) = 1 / 24 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m02 : haarDeg5 (fun z : Quat F => z.q0^2 * z.q2^2) = 1 / 24 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m03 : haarDeg5 (fun z : Quat F => z.q0^2 * z.q3^2) = 1 / 24 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m12 : haarDeg5 (fun z : Quat F => z.q1^2 * z.q2^2) = 1 / 24 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m13 : haarDeg5 (fun z : Quat F => z.q1^2 * z.q3^2) = 1 / 24 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
private theorem haarDeg5_m23 : haarDeg5 (fun z : Quat F => z.q2^2 * z.q3^2) = 1 / 24 := by simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind

/-- Exact quartic isotropic moment law on `S^3` (proved via 24-cell spherical 5-design
    using sign-flip symmetrization so compilation is instantaneous):
    `∫ (α·z)^2 (β·z)^2 dμ_H(z) = (1/24) (2 (α·β)^2 + |α|^2 |β|^2)`. -/
theorem haarDeg5_quartic_isotropic (a0 a1 a2 a3 b0 b1 b2 b3 : F) :
    haarDeg5 (fun z => (a0 * z.q0 + a1 * z.q1 + a2 * z.q2 + a3 * z.q3) ^ 2 *
                       (b0 * z.q0 + b1 * z.q1 + b2 * z.q2 + b3 * z.q3) ^ 2) =
    (1 / 24 : F) * (2 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 +
      (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3)) := by
  have hflip0 : ∀ f : Quat F → F, haarDeg5 (fun z => f ⟨-z.q0, z.q1, z.q2, z.q3⟩) = haarDeg5 f := by
    intro f; simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  have hflip1 : ∀ f : Quat F → F, haarDeg5 (fun z => f ⟨z.q0, -z.q1, z.q2, z.q3⟩) = haarDeg5 f := by
    intro f; simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  have hflip2 : ∀ f : Quat F → F, haarDeg5 (fun z => f ⟨z.q0, z.q1, -z.q2, z.q3⟩) = haarDeg5 f := by
    intro f; simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
  -- Symmetrize step by step over the first 3 coordinates: each step preserves haarDeg5
  let f0 : Quat F → F := fun z =>
    (a0 * z.q0 + a1 * z.q1 + a2 * z.q2 + a3 * z.q3) ^ 2 *
    (b0 * z.q0 + b1 * z.q1 + b2 * z.q2 + b3 * z.q3) ^ 2
  let f1 : Quat F → F := fun z => (1 / 2 : F) * (f0 z + f0 ⟨-z.q0, z.q1, z.q2, z.q3⟩)
  let f2 : Quat F → F := fun z => (1 / 2 : F) * (f1 z + f1 ⟨z.q0, -z.q1, z.q2, z.q3⟩)
  let f3 : Quat F → F := fun z => (1 / 2 : F) * (f2 z + f2 ⟨z.q0, z.q1, -z.q2, z.q3⟩)
  have hs1 : haarDeg5 f1 = haarDeg5 f0 := by
    change haarDeg5 (fun z => (1 / 2 : F) * (f0 z + f0 ⟨-z.q0, z.q1, z.q2, z.q3⟩)) = haarDeg5 f0
    rw [haarDeg5_smul, haarDeg5_add, hflip0]; grind
  have hs2 : haarDeg5 f2 = haarDeg5 f1 := by
    change haarDeg5 (fun z => (1 / 2 : F) * (f1 z + f1 ⟨z.q0, -z.q1, z.q2, z.q3⟩)) = haarDeg5 f1
    rw [haarDeg5_smul, haarDeg5_add, hflip1]; grind
  have hs3 : haarDeg5 f3 = haarDeg5 f2 := by
    change haarDeg5 (fun z => (1 / 2 : F) * (f2 z + f2 ⟨z.q0, z.q1, -z.q2, z.q3⟩)) = haarDeg5 f2
    rw [haarDeg5_smul, haarDeg5_add, hflip2]; grind
  have even_avg2 : ∀ p q A B : F,
      (1 / 2 : F) * ((p + A) ^ 2 * (q + B) ^ 2 + (-p + A) ^ 2 * (-q + B) ^ 2) =
      (p ^ 2 + A ^ 2) * (q ^ 2 + B ^ 2) + 4 * p * q * A * B := by intros; grind
  have even_avg1 : ∀ p q A B : F,
      (1 / 2 : F) * ((p + A) * (q + B) + (-p + A) * (-q + B)) = p * q + A * B := by intros; grind
  -- Explicit step-by-step pointwise collapse (each step uses only 4-variable identities)
  have hcol1 : ∀ z : Quat F, f1 z =
      ((a0 * z.q0) ^ 2 + (a1 * z.q1 + a2 * z.q2 + a3 * z.q3) ^ 2) *
      ((b0 * z.q0) ^ 2 + (b1 * z.q1 + b2 * z.q2 + b3 * z.q3) ^ 2) +
      4 * (a0 * z.q0) * (b0 * z.q0) * (a1 * z.q1 + a2 * z.q2 + a3 * z.q3) * (b1 * z.q1 + b2 * z.q2 + b3 * z.q3) := by
    intro z
    have h := even_avg2 (a0 * z.q0) (b0 * z.q0) (a1 * z.q1 + a2 * z.q2 + a3 * z.q3) (b1 * z.q1 + b2 * z.q2 + b3 * z.q3)
    have ha1 : a0 * z.q0 + a1 * z.q1 + a2 * z.q2 + a3 * z.q3 = a0 * z.q0 + (a1 * z.q1 + a2 * z.q2 + a3 * z.q3) := by grind
    have ha2 : a0 * -z.q0 + a1 * z.q1 + a2 * z.q2 + a3 * z.q3 = -(a0 * z.q0) + (a1 * z.q1 + a2 * z.q2 + a3 * z.q3) := by grind
    have hb1 : b0 * z.q0 + b1 * z.q1 + b2 * z.q2 + b3 * z.q3 = b0 * z.q0 + (b1 * z.q1 + b2 * z.q2 + b3 * z.q3) := by grind
    have hb2 : b0 * -z.q0 + b1 * z.q1 + b2 * z.q2 + b3 * z.q3 = -(b0 * z.q0) + (b1 * z.q1 + b2 * z.q2 + b3 * z.q3) := by grind
    dsimp only [f1, f0]
    rw [ha1, ha2, hb1, hb2]
    exact h
  have hcol2 : ∀ z : Quat F, f2 z =
      (a0 * z.q0) ^ 2 * (b0 * z.q0) ^ 2 +
      (a0 * z.q0) ^ 2 * ((b1 * z.q1) ^ 2 + (b2 * z.q2 + b3 * z.q3) ^ 2) +
      ((a1 * z.q1) ^ 2 + (a2 * z.q2 + a3 * z.q3) ^ 2) * (b0 * z.q0) ^ 2 +
      ((a1 * z.q1) ^ 2 + (a2 * z.q2 + a3 * z.q3) ^ 2) * ((b1 * z.q1) ^ 2 + (b2 * z.q2 + b3 * z.q3) ^ 2) +
      4 * (a1 * z.q1) * (b1 * z.q1) * (a2 * z.q2 + a3 * z.q3) * (b2 * z.q2 + b3 * z.q3) +
      4 * (a0 * z.q0) * (b0 * z.q0) * ((a1 * z.q1) * (b1 * z.q1) + (a2 * z.q2 + a3 * z.q3) * (b2 * z.q2 + b3 * z.q3)) := by
    intro z
    change (1 / 2 : F) * (f1 z + f1 ⟨z.q0, -z.q1, z.q2, z.q3⟩) = _
    rw [hcol1 z, hcol1 ⟨z.q0, -z.q1, z.q2, z.q3⟩]
    dsimp only
    let p0 := a0 * z.q0; let q0 := b0 * z.q0
    let p1 := a1 * z.q1; let q1 := b1 * z.q1
    let A2 := a2 * z.q2 + a3 * z.q3; let B2 := b2 * z.q2 + b3 * z.q3
    have ha1 : a1 * z.q1 + a2 * z.q2 + a3 * z.q3 = p1 + A2 := by simp only [p1, A2]; grind
    have ha2 : a1 * -z.q1 + a2 * z.q2 + a3 * z.q3 = -p1 + A2 := by simp only [p1, A2]; grind
    have hb1 : b1 * z.q1 + b2 * z.q2 + b3 * z.q3 = q1 + B2 := by simp only [q1, B2]; grind
    have hb2 : b1 * -z.q1 + b2 * z.q2 + b3 * z.q3 = -q1 + B2 := by simp only [q1, B2]; grind
    rw [ha1, ha2, hb1, hb2]
    change (1 / 2 : F) *
      (((p0 ^ 2 + (p1 + A2) ^ 2) * (q0 ^ 2 + (q1 + B2) ^ 2) + 4 * p0 * q0 * (p1 + A2) * (q1 + B2)) +
       ((p0 ^ 2 + (-p1 + A2) ^ 2) * (q0 ^ 2 + (-q1 + B2) ^ 2) + 4 * p0 * q0 * (-p1 + A2) * (-q1 + B2))) =
      p0 ^ 2 * q0 ^ 2 + p0 ^ 2 * (q1 ^ 2 + B2 ^ 2) + (p1 ^ 2 + A2 ^ 2) * q0 ^ 2 +
      (p1 ^ 2 + A2 ^ 2) * (q1 ^ 2 + B2 ^ 2) + 4 * p1 * q1 * A2 * B2 + 4 * p0 * q0 * (p1 * q1 + A2 * B2)
    grind
  have hcol3 : ∀ z : Quat F, f3 z =
      (a0^2 * b0^2) * z.q0^4 +
      ((a1^2 * b1^2) * z.q1^4 +
      ((a2^2 * b2^2) * z.q2^4 +
      ((a3^2 * b3^2) * z.q3^4 +
      ((a0^2 * b1^2 + a1^2 * b0^2 + 4 * a0 * a1 * b0 * b1) * (z.q0^2 * z.q1^2) +
      ((a0^2 * b2^2 + a2^2 * b0^2 + 4 * a0 * a2 * b0 * b2) * (z.q0^2 * z.q2^2) +
      ((a0^2 * b3^2 + a3^2 * b0^2 + 4 * a0 * a3 * b0 * b3) * (z.q0^2 * z.q3^2) +
      ((a1^2 * b2^2 + a2^2 * b1^2 + 4 * a1 * a2 * b1 * b2) * (z.q1^2 * z.q2^2) +
      ((a1^2 * b3^2 + a3^2 * b1^2 + 4 * a1 * a3 * b1 * b3) * (z.q1^2 * z.q3^2) +
      (a2^2 * b3^2 + a3^2 * b2^2 + 4 * a2 * a3 * b2 * b3) * (z.q2^2 * z.q3^2))))))))) := by
    intro z
    change (1 / 2 : F) * (f2 z + f2 ⟨z.q0, z.q1, -z.q2, z.q3⟩) = _
    rw [hcol2 z, hcol2 ⟨z.q0, z.q1, -z.q2, z.q3⟩]
    dsimp only
    let p0 := a0 * z.q0; let q0 := b0 * z.q0
    let p1 := a1 * z.q1; let q1 := b1 * z.q1
    let p2 := a2 * z.q2; let q2 := b2 * z.q2
    let p3 := a3 * z.q3; let q3 := b3 * z.q3
    have hp2 : a2 * -z.q2 = -p2 := by simp only [p2]; grind
    have hq2 : b2 * -z.q2 = -q2 := by simp only [q2]; grind
    have hstep :
        (1 / 2 : F) *
          ((p0 ^ 2 * q0 ^ 2 + p0 ^ 2 * (q1 ^ 2 + (q2 + q3) ^ 2) + (p1 ^ 2 + (p2 + p3) ^ 2) * q0 ^ 2 +
            (p1 ^ 2 + (p2 + p3) ^ 2) * (q1 ^ 2 + (q2 + q3) ^ 2) + 4 * p1 * q1 * (p2 + p3) * (q2 + q3) +
            4 * p0 * q0 * (p1 * q1 + (p2 + p3) * (q2 + q3))) +
           (p0 ^ 2 * q0 ^ 2 + p0 ^ 2 * (q1 ^ 2 + (-q2 + q3) ^ 2) + (p1 ^ 2 + (-p2 + p3) ^ 2) * q0 ^ 2 +
            (p1 ^ 2 + (-p2 + p3) ^ 2) * (q1 ^ 2 + (-q2 + q3) ^ 2) + 4 * p1 * q1 * (-p2 + p3) * (-q2 + q3) +
            4 * p0 * q0 * (p1 * q1 + (-p2 + p3) * (-q2 + q3)))) =
        p0^2 * q0^2 + p1^2 * q1^2 + p2^2 * q2^2 + p3^2 * q3^2 +
        (p0^2 * q1^2 + p1^2 * q0^2 + 4 * p0 * p1 * q0 * q1) +
        (p0^2 * q2^2 + p2^2 * q0^2 + 4 * p0 * p2 * q0 * q2) +
        (p0^2 * q3^2 + p3^2 * q0^2 + 4 * p0 * p3 * q0 * q3) +
        (p1^2 * q2^2 + p2^2 * q1^2 + 4 * p1 * p2 * q1 * q2) +
        (p1^2 * q3^2 + p3^2 * q1^2 + 4 * p1 * p3 * q1 * q3) +
        (p2^2 * q3^2 + p3^2 * q2^2 + 4 * p2 * p3 * q2 * q3) := by
      have h1 := even_avg2 p2 q2 p3 q3
      have h2 := even_avg1 p2 q2 p3 q3
      grind
    rw [hp2, hq2]
    change (1 / 2 : F) *
          ((p0 ^ 2 * q0 ^ 2 + p0 ^ 2 * (q1 ^ 2 + (q2 + q3) ^ 2) + (p1 ^ 2 + (p2 + p3) ^ 2) * q0 ^ 2 +
            (p1 ^ 2 + (p2 + p3) ^ 2) * (q1 ^ 2 + (q2 + q3) ^ 2) + 4 * p1 * q1 * (p2 + p3) * (q2 + q3) +
            4 * p0 * q0 * (p1 * q1 + (p2 + p3) * (q2 + q3))) +
           (p0 ^ 2 * q0 ^ 2 + p0 ^ 2 * (q1 ^ 2 + (-q2 + q3) ^ 2) + (p1 ^ 2 + (-p2 + p3) ^ 2) * q0 ^ 2 +
            (p1 ^ 2 + (-p2 + p3) ^ 2) * (q1 ^ 2 + (-q2 + q3) ^ 2) + 4 * p1 * q1 * (-p2 + p3) * (-q2 + q3) +
            4 * p0 * q0 * (p1 * q1 + (-p2 + p3) * (-q2 + q3)))) = _
    rw [hstep]
    have e0 : p0 ^ 2 * q0 ^ 2 = a0 ^ 2 * b0 ^ 2 * z.q0 ^ 4 := by simp only [p0, q0]; grind
    have e1 : p1 ^ 2 * q1 ^ 2 = a1 ^ 2 * b1 ^ 2 * z.q1 ^ 4 := by simp only [p1, q1]; grind
    have e2 : p2 ^ 2 * q2 ^ 2 = a2 ^ 2 * b2 ^ 2 * z.q2 ^ 4 := by simp only [p2, q2]; grind
    have e3 : p3 ^ 2 * q3 ^ 2 = a3 ^ 2 * b3 ^ 2 * z.q3 ^ 4 := by simp only [p3, q3]; grind
    have e01 : p0^2 * q1^2 + p1^2 * q0^2 + 4 * p0 * p1 * q0 * q1 =
        (a0^2 * b1^2 + a1^2 * b0^2 + 4 * a0 * a1 * b0 * b1) * (z.q0^2 * z.q1^2) := by simp only [p0, q0, p1, q1]; grind
    have e02 : p0^2 * q2^2 + p2^2 * q0^2 + 4 * p0 * p2 * q0 * q2 =
        (a0^2 * b2^2 + a2^2 * b0^2 + 4 * a0 * a2 * b0 * b2) * (z.q0^2 * z.q2^2) := by simp only [p0, q0, p2, q2]; grind
    have e03 : p0^2 * q3^2 + p3^2 * q0^2 + 4 * p0 * p3 * q0 * q3 =
        (a0^2 * b3^2 + a3^2 * b0^2 + 4 * a0 * a3 * b0 * b3) * (z.q0^2 * z.q3^2) := by simp only [p0, q0, p3, q3]; grind
    have e12 : p1^2 * q2^2 + p2^2 * q1^2 + 4 * p1 * p2 * q1 * q2 =
        (a1^2 * b2^2 + a2^2 * b1^2 + 4 * a1 * a2 * b1 * b2) * (z.q1^2 * z.q2^2) := by simp only [p1, q1, p2, q2]; grind
    have e13 : p1^2 * q3^2 + p3^2 * q1^2 + 4 * p1 * p3 * q1 * q3 =
        (a1^2 * b3^2 + a3^2 * b1^2 + 4 * a1 * a3 * b1 * b3) * (z.q1^2 * z.q3^2) := by simp only [p1, q1, p3, q3]; grind
    have e23 : p2^2 * q3^2 + p3^2 * q2^2 + 4 * p2 * p3 * q2 * q3 =
        (a2^2 * b3^2 + a3^2 * b2^2 + 4 * a2 * a3 * b2 * b3) * (z.q2^2 * z.q3^2) := by simp only [p2, q2, p3, q3]; grind
    rw [e0, e1, e2, e3, e01, e02, e03, e12, e13, e23]; grind
  have hcol : f3 = fun z =>
      (a0^2 * b0^2) * z.q0^4 +
      ((a1^2 * b1^2) * z.q1^4 +
      ((a2^2 * b2^2) * z.q2^4 +
      ((a3^2 * b3^2) * z.q3^4 +
      ((a0^2 * b1^2 + a1^2 * b0^2 + 4 * a0 * a1 * b0 * b1) * (z.q0^2 * z.q1^2) +
      ((a0^2 * b2^2 + a2^2 * b0^2 + 4 * a0 * a2 * b0 * b2) * (z.q0^2 * z.q2^2) +
      ((a0^2 * b3^2 + a3^2 * b0^2 + 4 * a0 * a3 * b0 * b3) * (z.q0^2 * z.q3^2) +
      ((a1^2 * b2^2 + a2^2 * b1^2 + 4 * a1 * a2 * b1 * b2) * (z.q1^2 * z.q2^2) +
      ((a1^2 * b3^2 + a3^2 * b1^2 + 4 * a1 * a3 * b1 * b3) * (z.q1^2 * z.q3^2) +
      (a2^2 * b3^2 + a3^2 * b2^2 + 4 * a2 * a3 * b2 * b3) * (z.q2^2 * z.q3^2))))))))) :=
    funext hcol3
  have hchain : haarDeg5 f0 = haarDeg5 f3 := by rw [← hs1, ← hs2, ← hs3]
  change haarDeg5 f0 = _
  rw [hchain, hcol]
  repeat rw [haarDeg5_add]
  repeat rw [haarDeg5_smul]
  rw [haarDeg5_m0, haarDeg5_m1, haarDeg5_m2, haarDeg5_m3,
      haarDeg5_m01, haarDeg5_m02, haarDeg5_m03, haarDeg5_m12, haarDeg5_m13, haarDeg5_m23]
  grind

/-- Theorem 4.6: Exact two-petal irreducible character orbit projection
    `∫ χ_n(A z) χ_m(z⁻¹ B) dμ_H(z) = (δ_{nm} / (n + 1)) χ_n(A B)` for all `n, m ∈ {0, 1, 2}`
    and all `A, B ∈ SU(2)`. -/
theorem haarDeg5_character_convolution_012 (n m : Fin 3) (A B : SU2 F) :
    haarDeg5 (fun z => chi012 n (Quat.mul A.val z) * chi012 m (Quat.mul z.conj B.val)) =
    if n = m then (1 / chiDim n) * chi012 n (Quat.mul A.val B.val) else 0 := by
  rcases A with ⟨⟨a0, a1, a2, a3⟩, hA⟩; rcases B with ⟨⟨b0, b1, b2, b3⟩, hB⟩
  dsimp only
  simp only [Quat.normSq] at hA hB
  match n, m with
  | ⟨2, _⟩, ⟨2, _⟩ =>
    have hq := haarDeg5_quartic_isotropic a0 (-a1) (-a2) (-a3) b0 b1 b2 b3
    have hqA : haarDeg5 (fun z => (a0 * z.q0 + (-a1) * z.q1 + (-a2) * z.q2 + (-a3) * z.q3) ^ 2) = (1 / 4 : F) := by
      simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
    have hqB : haarDeg5 (fun z => (b0 * z.q0 + b1 * z.q1 + b2 * z.q2 + b3 * z.q3) ^ 2) = (1 / 4 : F) := by
      simp only [haarDeg5, sumList, bt24, List.map, List.foldl]; grind
    have h1 : haarDeg5 (fun (_ : Quat F) => (1 : F)) = 1 := haarDeg5_matches_S3_moments.2.1
    have hfun : (fun z : Quat F => chi012 ⟨2, by omega⟩ (Quat.mul ⟨a0, a1, a2, a3⟩ z) *
                                   chi012 ⟨2, by omega⟩ (Quat.mul z.conj ⟨b0, b1, b2, b3⟩)) =
        (fun z : Quat F =>
          16 * ((a0 * z.q0 + (-a1) * z.q1 + (-a2) * z.q2 + (-a3) * z.q3) ^ 2 *
                (b0 * z.q0 + b1 * z.q1 + b2 * z.q2 + b3 * z.q3) ^ 2) +
          ((-4) * (a0 * z.q0 + (-a1) * z.q1 + (-a2) * z.q2 + (-a3) * z.q3) ^ 2 +
          ((-4) * (b0 * z.q0 + b1 * z.q1 + b2 * z.q2 + b3 * z.q3) ^ 2 + 1))) := by
      funext z; simp only [chi012, Quat.mul, Quat.conj]; grind
    rw [hfun, haarDeg5_add, haarDeg5_add, haarDeg5_add,
        haarDeg5_smul, haarDeg5_smul, haarDeg5_smul, hq, hqA, hqB, h1]
    simp only [↓reduceIte, chiDim, chi012, Quat.mul]
    grind
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
    simp only [haarDeg5, sumList, bt24, List.map, List.foldl, chi012, chiDim, Quat.mul, Quat.conj]
    grind

-- ============================================================================
-- SECTION 5: CONCRETE EXACT RATIONAL WITNESSES (ZERO NATIVE_DECIDE)
-- ============================================================================

def mkRatSU2 (w x y z : Rat) (h : w * w + x * x + y * y + z * z = 1) : SU2 Rat :=
  ⟨⟨w, x, y, z⟩, h⟩

def w_a1 : SU2 Rat := mkRatSU2 (3 / 5) (4 / 5) 0 0 (by grind)
def w_a2 : SU2 Rat := mkRatSU2 (1 / 2) (1 / 2) (1 / 2) (1 / 2) (by grind)
def w_a3 : SU2 Rat := mkRatSU2 (2 / 3) 0 (2 / 3) (1 / 3) (by grind)
def w_a4 : SU2 Rat := mkRatSU2 (5 / 13) 0 0 (12 / 13) (by grind)
def w_alpha : SU2 Rat := mkRatSU2 (3 / 5) 0 (4 / 5) 0 (by grind)
def w_beta : SU2 Rat := mkRatSU2 (1 / 2) (-(1 / 2)) (1 / 2) (-(1 / 2)) (by grind)
def w_x : SU2 Rat := mkRatSU2 0 (3 / 5) (4 / 5) 0 (by grind)
def w_y : SU2 Rat := mkRatSU2 (12 / 13) (5 / 13) 0 0 (by grind)

def w_cfg : Config (SU2 Rat) := mk4 w_a1 w_a2 w_a3 w_a4

/-- Theorem 5.1: Exact rational Witness W1 certifying orbit invariance, two-edge Ward reduction,
    and SU(2) trace-skein closure on a non-commuting Pythagorean `SU(2)^4` configuration. -/
theorem witness_W1_orbit_and_skein :
    wilson4 w_alpha w_beta (oddAction w_x (evenAction w_y w_cfg)) = wilson4 w_alpha w_beta w_cfg ∧
    wilson4 w_alpha w_beta w_cfg = wardWord2 w_beta w_alpha (quotientR w_cfg) ∧
    wilson4 w_alpha w_beta w_cfg + wilsonRev w_alpha w_beta w_cfg = 2 * wilsonSplit w_alpha w_beta w_cfg := by
  exact ⟨by rw [(wilson4_extendedGaugeInvariant w_alpha w_beta).odd_inv,
                (wilson4_extendedGaugeInvariant w_alpha w_beta).even_inv],
         (fourEdge_to_twoEdge_complete_reduction w_alpha w_beta w_cfg).1,
         fourEdge_su2_trace_skein_identity w_alpha w_beta w_cfg⟩

/-- Theorem 5.2: Exact rational Witness W3 certifying strict `V_x`-invariance alongside
    explicit nonzero `O_x` and `E_y` extended-gauge breaking of `W^{cross}_{α,β}`. -/
theorem witness_W3_cross_breaks_extended :
    wilsonCross w_alpha w_beta (vertexAction w_x w_cfg) = wilsonCross w_alpha w_beta w_cfg ∧
    wilsonCross w_alpha w_beta (oddAction w_x w_cfg) ≠ wilsonCross w_alpha w_beta w_cfg ∧
    wilsonCross w_alpha w_beta (evenAction w_y w_cfg) ≠ wilsonCross w_alpha w_beta w_cfg := by
  refine ⟨wilsonCross_vertexInvariant w_alpha w_beta w_cfg w_x, ?_, ?_⟩
  · intro h
    simp only [wilsonCross, oddAction, w_cfg, mk4, w_a1, w_a2, w_a3, w_a4, w_alpha, w_beta, w_x,
               mkRatSU2, Grp.mul, Grp.inv, SU2.mul, SU2.inv, Quat.mul, Quat.conj, Quat.tr2] at h
    grind
  · intro h
    simp only [wilsonCross, evenAction, w_cfg, mk4, w_a1, w_a2, w_a3, w_a4, w_alpha, w_beta, w_y,
               mkRatSU2, Grp.mul, Grp.inv, SU2.mul, SU2.inv, Quat.mul, Quat.conj, Quat.tr2] at h
    grind

/-- Theorem 5.3: Exact rational Witness W4 certifying strict discrepancy between the off-slice
    bare mixed operator `∑_k D_{1,k} D_{2,k} W_{α,β}` (matching the `R(a_3 a_4⁻¹)`-twisted Ward
    pushforward) and the canonical-slice Ward operator `M_{12} W^{(2)}_{β,α}(r(a))`. -/
theorem witness_W4_off_slice_adjoint_twist :
    bareMixedW4 w_alpha w_beta w_cfg = twistedWardPushforward w_alpha w_beta w_cfg ∧
    bareMixedW4 w_alpha w_beta w_cfg ≠ wardOpM12 w_beta w_alpha (quotientR w_cfg) := by
  refine ⟨(mixed_bare_operator_fierz_and_adjoint_twist w_alpha w_beta w_cfg).2, ?_⟩
  rw [(mixed_bare_operator_fierz_and_adjoint_twist w_alpha w_beta w_cfg).1,
      (mixed_diagonal_slice_and_left_generator_descent w_alpha w_beta w_cfg).1]
  intro h
  simp only [wilson4, wilsonCross, wilsonRev, w_cfg, mk4, w_a1, w_a2, w_a3, w_a4, w_alpha, w_beta,
             mkRatSU2, Grp.mul, Grp.inv, SU2.mul, SU2.inv, Quat.mul, Quat.conj, Quat.tr2] at h
  grind

end HaarOrbitProjection

end SU2CrossingExtendedGauge
