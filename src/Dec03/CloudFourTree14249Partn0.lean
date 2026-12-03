import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14249
def cn0 : Cut := ⟨14249,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨14776853202035338,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨17209618387762609,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18276414999717458,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨21794707448412529,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
end FifthStrict.CloudFourTree14249
