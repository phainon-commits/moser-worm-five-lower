import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14342
def cn00 : Cut := ⟨14342,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-7534522176590841,-7265432098855454),(7819128280942424,8159090380113834),(-9687242798473938,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨8990260811235423,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨5621979093674184,[0, 9, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2047403041829709,[0, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13852495474783688,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨18301675040959740,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨20825210668537130,[0, 9, 7, 8, 10, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2418569906908058,[0, 9, 8, 10, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
end FifthStrict.CloudFourTree14342
