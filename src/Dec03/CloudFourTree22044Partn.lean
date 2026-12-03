import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22044
def cn : Cut := ⟨22044,[(61310060517579817,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(8159090380113834,8499052479285243),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2965515006420988,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19080942630560527,[7, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3722451496982182,[7, 1, 11, 4, 12, 0, 2]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨46288684903964237,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22044
