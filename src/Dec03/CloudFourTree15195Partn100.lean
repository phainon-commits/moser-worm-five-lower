import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15195
def cn100 : Cut := ⟨15195,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨7343227718507442,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨25185767298784439,[4, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12500341378313459,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27028257642322595,[6, 2, 1, 11, 8, 4, 0]⟩,.terminal⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
end FifthStrict.CloudFourTree15195
