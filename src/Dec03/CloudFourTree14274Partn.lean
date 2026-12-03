import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14274
def cn : Cut := ⟨14274,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨10115255467514409,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6658684170683601,[0, 9, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4559277017074128,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨691704696233696,[8, 3, 4, 12, 0, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨25749497106360256,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18425509061034544,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5857666519027299,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14274
