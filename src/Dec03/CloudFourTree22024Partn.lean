import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22024
def cn : Cut := ⟨22024,[(61310060517579817,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8159090380113834,8499052479285243),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨1682071187902077,[0, 9, 6, 7, 3, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨3717583145531374,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24737275068436360,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨41920664636058123,[7, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22024
