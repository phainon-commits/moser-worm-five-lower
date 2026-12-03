import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30480
def cn : Cut := ⟨30480,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(21757574346970226,24477271140341504),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]⟩
def fn : AnnotatedLeaf := [⟨⟨1033666362801617,[0, 11, 6, 2, 3, 1, 10]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨7819129337178436,[0, 6, 2, 9, 3, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20320382741735127,[11, 2, 7, 3, 4, 10]⟩,.terminal⟩,⟨⟨24966000149211424,[0, 11, 6, 2, 9, 3, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17918415447001329,[0, 2, 7, 9, 3, 10]⟩,.terminal⟩]
def tn : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree30480
