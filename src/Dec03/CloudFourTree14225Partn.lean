import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14225
def cn : Cut := ⟨14225,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨13949105338748249,[0, 9, 6, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21387288962068576,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16194771321798612,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20526428415312497,[0, 9, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done))))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14225
