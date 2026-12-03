import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22438
def cn : Cut := ⟨22438,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨17513170442495752,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11398896736921952,[0, 6, 7, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨21701043889111823,[0, 9, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨21444482969398407,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22438
