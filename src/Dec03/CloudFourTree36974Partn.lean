import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36974
def cn : Cut := ⟨36974,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,4421398595017775),(-13598483966856393,-12918559768513574),(-7534522176590841,-6996342021120067),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-3059658892542689,-2719696793371279),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨5008365168284773,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12179535204728274,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22334605961868224,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨32535087703046663,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36974
