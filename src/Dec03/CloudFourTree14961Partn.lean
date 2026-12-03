import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14961
def cn : Cut := ⟨14961,[(61887292611862537,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,4421398595017775),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4862549555233895,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8932043319342577,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19794386866948298,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11713648752137906,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨26754965544265257,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14961
