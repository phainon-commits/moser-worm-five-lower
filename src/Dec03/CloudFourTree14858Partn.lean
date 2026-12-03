import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14858
def cn : Cut := ⟨14858,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14858
