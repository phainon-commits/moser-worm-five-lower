import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14827
def cn : Cut := ⟨14827,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨4417529281250388,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨32448954634284655,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5430207180251443,[0, 6, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨6819713726038356,[0, 6, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨22941189216103093,[0, 6, 7, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14827
