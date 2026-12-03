import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35684
def cn1010 : Cut := ⟨35684,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn1010 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn1010 : CornerProof.Search := .done
theorem checkn1010 : CornerKernel.rawCheck fn1010 tn1010 cn1010.box = true := by decide +kernel
theorem arean1010 : StrictCut cn1010 := physical cn1010 fn1010 tn1010 checkn1010
end FifthStrict.CloudFourTree35684
