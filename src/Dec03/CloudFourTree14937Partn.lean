import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14937
def cn : Cut := ⟨14937,[(61858469574247367,61887292611862537),(85730010373451121,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨6370257077300166,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18670069364665134,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29493245729663506,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨17524021866299129,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14937
