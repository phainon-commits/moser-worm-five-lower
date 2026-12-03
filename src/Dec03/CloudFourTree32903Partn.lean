import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32903
def cn : Cut := ⟨32903,[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree32903
