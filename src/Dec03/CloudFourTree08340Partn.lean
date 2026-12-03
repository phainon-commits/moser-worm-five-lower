import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08340
def cn : Cut := ⟨8340,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨40230277698800908,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13396332528352014,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18430983810775013,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree08340
