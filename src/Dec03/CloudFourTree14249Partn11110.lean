import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14249
def cn11110 : Cut := ⟨14249,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn11110 : AnnotatedLeaf := [⟨⟨4242740040083715,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8701160564798746,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35137010866056285,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19415139698870538,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4561542868118650,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn11110 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
theorem checkn11110 : CornerKernel.rawCheck fn11110 tn11110 cn11110.box = true := by decide +kernel
theorem arean11110 : StrictCut cn11110 := physical cn11110 fn11110 tn11110 checkn11110
end FifthStrict.CloudFourTree14249
