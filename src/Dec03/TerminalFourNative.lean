import Dec03.CornerKernel
import Dec03.TerminalIntegerCuts

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
namespace FifthStrict.TerminalFourNative

def StrictCut (c : Cut) : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), inBox nativeReal (nativeCoord p) 0 c.box → U4 < normArea5 p w

theorem physical (c : Cut) (fan : AnnotatedLeaf) (tree : CornerProof.Search)
    (h : CornerKernel.rawCheck fan tree c.box = true) : StrictCut c :=
  fun p w inside => CornerKernel.strict c.box fan tree p w h inside

theorem simple (c : Cut) (rule : FullHigh.Rule)
    (h : FullHigh.check rule c.box = true) : StrictCut c :=
  fun p w inside => FullHigh.rule_strict rule c.box p w h inside

def checkBatch (rows : List (AnnotatedLeaf × CornerProof.Search × Box)) : Bool :=
  rows.all fun r => CornerKernel.rawCheck r.1 r.2.1 r.2.2

theorem check_of_batch {rows : List (AnnotatedLeaf × CornerProof.Search × Box)}
    (ok : checkBatch rows = true) (i : Nat)
    {fan : AnnotatedLeaf} {tree : CornerProof.Search} {box : Box}
    (hi : rows[i]? = some (fan, tree, box)) :
    CornerKernel.rawCheck fan tree box = true :=
  (List.all_eq_true.mp ok) (fan, tree, box) (List.mem_of_getElem? hi)

#print axioms physical
#print axioms simple
end FifthStrict.TerminalFourNative
