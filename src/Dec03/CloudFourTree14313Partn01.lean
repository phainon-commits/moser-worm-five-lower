import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14313
def cn01 : Cut := ⟨14313,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7819128280942424,8159090380113834),(-9149062643003164,-8610882487532389),(3059658892542687,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨21627935169248620,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8489198179962193,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨41940460688717122,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
end FifthStrict.CloudFourTree14313
