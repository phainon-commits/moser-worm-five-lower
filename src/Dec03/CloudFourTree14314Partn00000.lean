import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14314
def cn00000 : Cut := ⟨14314,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(7479166181771014,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn00000 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 12, 0]⟩,.terminal⟩]
def tn00000 : CornerProof.Search := .done
theorem checkn00000 : CornerKernel.rawCheck fn00000 tn00000 cn00000.box = true := by decide +kernel
theorem arean00000 : StrictCut cn00000 := physical cn00000 fn00000 tn00000 checkn00000
end FifthStrict.CloudFourTree14314
