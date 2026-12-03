import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22799
def cn11 : Cut := ⟨22799,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨55659075689646627,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16398518348281308,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
end FifthStrict.CloudFourTree22799
