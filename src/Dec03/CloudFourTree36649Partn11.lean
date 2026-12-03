import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36649
def cn11 : Cut := ⟨36649,[(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨16558577576074748,[0, 9, 7, 2, 8, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨29992880981046700,[0, 7, 2, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨25506135480806487,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
end FifthStrict.CloudFourTree36649
