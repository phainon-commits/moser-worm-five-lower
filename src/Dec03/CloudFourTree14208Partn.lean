import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14208
def cn : Cut := ⟨14208,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨3287886922434103,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12278408816313509,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14354487902390034,[7, 3, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨5411118912829132,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30706818358051677,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6018873125909478,[2, 3, 4, 12, 0]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14208
