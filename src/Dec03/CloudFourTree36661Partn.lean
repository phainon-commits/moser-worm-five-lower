import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36661
def cn : Cut := ⟨36661,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8499052479285243,8839014578456653),(-11570873342621648,-11301783264886261),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨59797114604441352,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12260479433486583,[0, 9, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36661
