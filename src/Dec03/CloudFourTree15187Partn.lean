import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15187
def cn : Cut := ⟨15187,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-7534522176590841,-6996342021120067),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨6099505849749916,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8973358981994788,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7284331717623358,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3813576967740849,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32465993268447276,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13420827252371745,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree15187
