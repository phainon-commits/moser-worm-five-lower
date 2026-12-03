import Cloud.Joint.Cover
import Cloud.Joint.Physical
open MoserWorm WormCoverage
namespace FifthStrict.CloudJoint
open IntegerCaps
namespace Mixed
inductive Tree where
  | cap (c : IntegerCaps.Triple)
  | joint (a : ArcData)
  | fork (l r : Tree)

def project : Tree → _root_.Cloud.Joint.Cover.Tree
  | .cap c => .cap c
  | .joint _ => .joint
  | .fork l r => .fork (project l) (project r)

def pass (d : CutData) (h : Fin 2) (k : Fin 4) : Tree → Int → Int → Bool
  | .cap q,i,z => verifies q h k i z &&
      decide (wallOf q.a ∈ coreWalls d.core ∧ wallOf q.b ∈ coreWalls d.core ∧ wallOf q.c ∈ coreWalls d.core)
  | .joint a,i,z => decide (a.c.hand = h ∧ a.c.quarter = k ∧ (a.c.index:Int) = i ∧
       (a.c.denominator:Int) = z) && arcOK d a
  | .fork l r,i,z => pass d h k l (2*i) (2*z) && pass d h k r (2*i+1) (2*z)

theorem accepted {d : CutData} {e : PlacementEvidence} (hp : placementOK d e = true)
    (hc : provesCore d = true) (h : Fin 2) (k : Fin 4) (tree : Tree) (i z : Int)
    (ok : pass d h k tree i z = true) :
    _root_.Cloud.Joint.Cover.accepted d h k (project tree) i z := by
  induction tree generalizing i z with
  | cap q =>
    obtain ⟨good,walls⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨good,of_decide_eq_true walls⟩
  | joint a =>
    obtain ⟨eqs,ha⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨eh,ek,ei,ez⟩ := of_decide_eq_true eqs
    subst h; subst k; subst i; subst z
    intro p g t b inside small _ pose tl tu
    exact arc_sound hp hc a ha p g inside small t b pose (by simpa using tl) (by simpa using tu)
  | fork l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨hl _ _ a, hr _ _ b⟩

def allOK (d : CutData) (ts : Fin 2 → Fin 4 → Tree) : Bool :=
  decide (∀ h k, pass d h k (ts h k) 0 1 = true)

theorem reaches {d : CutData} {e : PlacementEvidence} (hp : placementOK d e = true)
    (hc : provesCore d = true) (ts : Fin 2 → Fin 4 → Tree) (ok : allOK d ts = true) :
    CloudLate.Reaches d.native :=
  _root_.Cloud.Joint.Cover.reaches d e hp hc (fun h k => project (ts h k))
    (fun h k => accepted hp hc h k _ _ _ (of_decide_eq_true ok h k))

#print axioms reaches
end Mixed
end FifthStrict.CloudJoint
