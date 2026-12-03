import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19602
def cn : Cut := ⟨19602,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨35717877354514863,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22990427510806521,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13349289172606551,[4, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree19602
