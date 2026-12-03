import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14965
def cn : Cut := ⟨14965,[(61887292611862537,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨7586695405496407,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2510660379198228,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3455507366454838,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15564766444863049,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26778478900703520,[0, 9, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14202728614211365,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨1958756927000525,[0, 9, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14965
