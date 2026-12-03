import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36658
def cn : Cut := ⟨36658,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8669033528870948,8839014578456653),(-11570873342621648,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨196730922666410,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8767279820454415,[0, 9, 7, 10, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6570358782158076,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29096821596639786,[0, 9, 2, 7, 10, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27426402916009247,[0, 9, 6, 2, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36658
