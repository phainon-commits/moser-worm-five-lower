import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14354
def cn : Cut := ⟨14354,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(3059658892542687,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨5540006962319376,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7907774901122746,[0, 2, 10, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10689802308752394,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17954724679452545,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29965285186280874,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14354
