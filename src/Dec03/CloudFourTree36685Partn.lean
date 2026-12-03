import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36685
def cn : Cut := ⟨36685,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨713543047143583,[7, 1, 3, 5, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨8404438849708011,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8117043404898417,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨34191592317963766,[7, 1, 3, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨20630976418214157,[0, 9, 2, 10, 1, 5, 12]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36685
