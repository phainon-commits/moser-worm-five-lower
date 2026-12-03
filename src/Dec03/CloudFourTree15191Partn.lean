import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15191
def cn : Cut := ⟨15191,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨1855871943167538,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1147713759318251,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5400296943057724,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5083945225825231,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6023617902308838,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨27131524245132744,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13405832382109488,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12008791637008117,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (1,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done) .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree15191
