import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22421
def cn : Cut := ⟨22421,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(8159090380113834,8499052479285243),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2029100993481332,[0, 2, 3, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20440044783213557,[0, 9, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49588448261233045,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22421
