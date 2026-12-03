import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36975
def cn : Cut := ⟨36975,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,4421398595017775),(-13598483966856393,-12918559768513574),(-7534522176590841,-6996342021120067),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨3504828844018761,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1214462148679751,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12509162512360052,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨2007248012850754,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3549154496530440,[2, 7, 1, 8, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨6783022575614995,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14543440409598344,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19546242078096678,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8400032960178156,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done) (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36975
