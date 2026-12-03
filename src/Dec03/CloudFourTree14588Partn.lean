import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14588
def cn : Cut := ⟨14588,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨18656127714772142,[0, 9, 7, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3672554419684530,[0, 6, 7, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1144706145108282,[0, 9, 7, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23042854820142786,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25541350938220194,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14588
