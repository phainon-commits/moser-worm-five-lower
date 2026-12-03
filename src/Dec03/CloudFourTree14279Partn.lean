import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14279
def cn : Cut := ⟨14279,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨13927706553089700,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨5126859702458186,[0, 7, 8, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨46985409611529590,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨216194399608189,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5801423771242269,[0, 9, 7, 8, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14279
