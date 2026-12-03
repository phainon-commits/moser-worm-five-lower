import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14859
def cn : Cut := ⟨14859,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨5424765967210451,[7, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2051146435887382,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨5677356513235815,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16937845948879542,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨36467504115823580,[7, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨5498975056891163,[2, 1, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14859
