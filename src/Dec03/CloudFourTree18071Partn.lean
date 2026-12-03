import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18071
def cn : Cut := ⟨18071,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨254026907344562,[0, 5, 12, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨37058927589369837,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5684943768136423,[0, 11, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29059695773077112,[0, 11, 5, 12, 1, 7, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree18071
