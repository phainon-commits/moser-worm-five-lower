import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15100
def cn : Cut := ⟨15100,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨10746644570831441,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨652424732629335,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12521291534818893,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48001346628523571,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨135886571124694,[0, 9, 7, 8, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done))) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree15100
