import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14564
def cn : Cut := ⟨14564,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4944511979782556,[0, 9, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26005314057163983,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1363525965447281,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6415719516831106,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨33328522518703007,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14564
