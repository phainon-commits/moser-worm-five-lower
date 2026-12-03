import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14877
def cn : Cut := ⟨14877,[(62489100142917890,63668139768255964),(313035020527258482,313919300246262037),(6189958033024885,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8159090380113834,8499052479285243),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨17622845397757633,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24168386535722731,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12228734172202797,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18037627932244772,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14877
