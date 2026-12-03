import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree25966
def cn : Cut := ⟨25966,[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(0,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-5439393586742557,0),(0,8189081831616332)]⟩
def fn : AnnotatedLeaf := [⟨⟨7842410525253930,[2, 1, 11, 4, 8]⟩,.terminal⟩,⟨⟨49131689825092315,[2, 10, 1, 11, 4, 8]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15083493687581690,[0, 6, 10, 1, 11, 4, 8, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree25966
