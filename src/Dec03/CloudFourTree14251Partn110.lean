import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14251
def cn110 : Cut := ⟨14251,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨3129275475661461,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17261600015577612,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨430499377041221,[0, 9, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7559007714891905,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30456893438352633,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13220318016403101,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def tn110 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done))
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
end FifthStrict.CloudFourTree14251
