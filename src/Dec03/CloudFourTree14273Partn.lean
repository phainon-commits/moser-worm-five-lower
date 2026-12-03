import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14273
def cn : Cut := ⟨14273,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨5018838806627415,[0, 9, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4255361287967428,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨16194568119383425,[0, 9, 2, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7529105967534978,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨39059719856414687,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14273
