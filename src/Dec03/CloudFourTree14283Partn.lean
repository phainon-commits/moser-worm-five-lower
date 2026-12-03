import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14283
def cn : Cut := ⟨14283,[(62489100142917890,63668139768255964),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨14600192970662616,[0, 9, 7, 2, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨40791857523663374,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14407600964140151,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨737522012999555,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨1520420566462238,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14283
