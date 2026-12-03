import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36110
def cn : Cut := ⟨36110,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨8221976123294645,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15458886817623569,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9160407462666088,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20008910630816911,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13806451406621888,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5400961596904833,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36110
