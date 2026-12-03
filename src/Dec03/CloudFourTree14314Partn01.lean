import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14314
def cn01 : Cut := ⟨14314,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨16268286713021521,[2, 10, 3, 11, 6, 12, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨10554647183574976,[0, 8, 10, 3, 11, 6, 12]⟩,.terminal⟩,⟨⟨22237858819704911,[0, 9, 8, 3, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22996801321626526,[0, 7, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
end FifthStrict.CloudFourTree14314
