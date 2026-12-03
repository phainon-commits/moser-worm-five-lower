import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32054
def cn : Cut := ⟨32054,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-10784031437325239,-8610882487532389),(13598483966856391,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done (.branch (1,2) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)) .done) .done) .done)))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree32054
