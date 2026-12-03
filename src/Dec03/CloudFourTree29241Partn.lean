import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29241
def cn : Cut := ⟨29241,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨23282201558715176,[4, 12, 9, 2, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨13246031253650117,[9, 8, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26546223549459611,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 4 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨8983137676103030,[9, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 4 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (0,0) (.branch (1,2) (.branch (0,1) .done .done) .done) .done)) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree29241
