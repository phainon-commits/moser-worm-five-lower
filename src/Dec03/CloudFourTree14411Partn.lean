import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14411
def cn : Cut := ⟨14411,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨25054749057642367,[8, 10, 3, 6, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1491388922112327,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16152339775203814,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨12388245401993579,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16970870880975847,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14411
