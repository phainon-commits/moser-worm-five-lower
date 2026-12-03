import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14314
def cn001 : Cut := ⟨14314,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(3059658892542687,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 4, 12]⟩,.terminal⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
end FifthStrict.CloudFourTree14314
