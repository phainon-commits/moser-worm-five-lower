import AngularSound
import FifthCapPosition
namespace FifthStrict.IntegerCaps
open FifthGridMap

/-- In grid coordinates, the cap inequality for one vertex of the posed fifth worm. -/
structure Probe where
  nx : Int
  ny : Int
  bound : Int
  vertex : Fin 10

def dot (e : Probe) (h k : Nat) : Int :=
  let p := coord h k e.vertex
  e.nx * p.1 + e.ny * p.2
def quarterDot (e : Probe) (h k : Nat) : Int :=
  let p := coord h k e.vertex
  e.ny * p.1 - e.nx * p.2

def Permitted (e : Probe) (h k : Nat) (t tx ty : ℝ) : Prop :=
  (1-t^2)*(dot e h k:ℝ) + 2*t*(quarterDot e h k:ℝ) +
    (1+t^2)*((e.nx:ℝ)*tx+(e.ny:ℝ)*ty) ≤ (e.bound:ℝ)*(1+t^2)

structure Triple where
  a : Probe
  b : Probe
  c : Probe
  u : Int
  v : Int
  w : Int

def mix (q : Triple) (f : Probe → Int) := q.u*f q.a + q.v*f q.b + q.w*f q.c
def A (q : Triple) (h k : Nat) := mix q (fun e => dot e h k) - mix q Probe.bound
def B (q : Triple) (h k : Nat) := 2*mix q (fun e => quarterDot e h k)
def C (q : Triple) (h k : Nat) := -mix q (fun e => dot e h k) - mix q Probe.bound
def L (q : Triple) (h k : Nat) (i z : Int) := A q h k*z^2 + B q h k*i*z + C q h k*i^2

def verifies (q : Triple) (h k : Nat) (i z : Int) : Bool := decide
  (0 ≤ q.u ∧ 0 ≤ q.v ∧ 0 ≤ q.w ∧ 0 < q.u+q.v+q.w ∧ mix q Probe.nx = 0 ∧
   mix q Probe.ny = 0 ∧ 0 < z ∧ 0 < L q h k i z ∧
   0 < 2*L q h k i z + B q h k*z + 2*C q h k*i ∧ 0 < L q h k (i+1) z)

theorem incompatible (q : Triple) (h k : Nat) (i z : Int)
    (ok : verifies q h k i z = true) (t tx ty : ℝ)
    (lo : (i:ℝ) ≤ (z:ℝ)*t) (hi : (z:ℝ)*t ≤ (i:ℝ)+1)
    (ha : Permitted q.a h k t tx ty) (hb : Permitted q.b h k t tx ty)
    (hc : Permitted q.c h k t tx ty) : False := by
  obtain ⟨hu,hv,hw,_,nx,ny,zz,ll,mm,rr⟩ := of_decide_eq_true ok
  have positive := FifthAngular.interval_poly_pos (A q h k) (B q h k) (C q h k) i z t
    (by exact_mod_cast zz) lo hi (by exact_mod_cast ll) (by exact_mod_cast mm) (by exact_mod_cast rr)
  have hx : (q.u:ℝ)*q.a.nx+(q.v:ℝ)*q.b.nx+(q.w:ℝ)*q.c.nx=0 := by exact_mod_cast nx
  have hy : (q.u:ℝ)*q.a.ny+(q.v:ℝ)*q.b.ny+(q.w:ℝ)*q.c.ny=0 := by exact_mod_cast ny
  have cancel := FifthCertificate.balanced_translation q.u q.v q.w
    q.a.nx q.b.nx q.c.nx q.a.ny q.b.ny q.c.ny tx ty hx hy
  have neg := add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by exact_mod_cast hu : (0:ℝ)≤q.u))
    (mul_le_mul_of_nonneg_left hb (by exact_mod_cast hv : (0:ℝ)≤q.v)))
    (mul_le_mul_of_nonneg_left hc (by exact_mod_cast hw : (0:ℝ)≤q.w))
  unfold A B C mix at positive
  push_cast at positive
  try dsimp only [Permitted] at neg
  have ce := congrArg (fun x : ℝ => (1+t^2)*x) cancel
  try dsimp only at ce
  linarith only [positive,neg,ce]

inductive Tree where
  | leaf (q : Triple)
  | fork (left right : Tree)

def accepts (h k : Nat) : Tree → Int → Int → Bool
  | .leaf q,i,z => verifies q h k i z
  | .fork l r,i,z => accepts h k l (2*i) (2*z) && accepts h k r (2*i+1) (2*z)
def admissible (h k : Nat) (t tx ty : ℝ) : Tree → Prop
  | .leaf q => Permitted q.a h k t tx ty ∧ Permitted q.b h k t tx ty ∧ Permitted q.c h k t tx ty
  | .fork l r => admissible h k t tx ty l ∧ admissible h k t tx ty r

theorem no_translation (h k : Nat) (s : Tree) (i z : Int)
    (ok : accepts h k s i z = true) (t tx ty : ℝ)
    (lo : (i:ℝ) ≤ (z:ℝ)*t) (hi : (z:ℝ)*t ≤ (i:ℝ)+1) :
    ¬admissible h k t tx ty s := by
  induction s generalizing i z with
  | leaf q =>
    rintro ⟨a,b,c⟩
    exact incompatible q h k i z ok t tx ty lo hi a b c
  | fork l r il ir =>
    intro fit
    obtain ⟨al,ar⟩ := Bool.and_eq_true_iff.mp ok
    by_cases mid : 2*((z:ℝ)*t) ≤ 2*(i:ℝ)+1
    · exact il (2*i) (2*z) al (by push_cast; linarith) (by push_cast; linarith) fit.1
    · exact ir (2*i+1) (2*z) ar (by push_cast; linarith) (by push_cast; linarith) fit.2

def chartsOk (charts : List Tree) : Bool :=
  charts.length == 8 && (List.range 8).all fun j =>
    (charts[j]?).any (fun t => accepts (j/4) (j%4) t 0 1)

theorem all_angles {charts : List Tree} (ok : chartsOk charts = true)
    {h k : Nat} (hh : h<2) (hk : k<4) (t tx ty : ℝ) (lo : 0≤t) (hi : t≤1) :
    ∃ s, charts[4*h+k]? = some s ∧ ¬admissible h k t tx ty s := by
  have m : 4*h+k ∈ List.range 8 := List.mem_range.mpr (by omega)
  have selected := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2) _ m
  cases e : charts[4*h+k]? with
  | none => simp [e] at selected
  | some s =>
    have ha : (4*h+k)/4=h := by omega
    have ka : (4*h+k)%4=k := by omega
    have checked : accepts h k s 0 1=true := by simpa [e,ha,ka] using selected
    exact ⟨s,rfl,no_translation h k s 0 1 checked t tx ty (by simpa using lo) (by simpa using hi)⟩
#print axioms incompatible
#print axioms all_angles
end FifthStrict.IntegerCaps
