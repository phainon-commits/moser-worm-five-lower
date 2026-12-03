import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35925
def cn : Cut := ⟨35925,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(6799241983428195,7139204082599604),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨17209554671639861,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨243087806696424,[2, 10, 1, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨11712559685375266,[0, 7, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16869799080525765,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26022592793690617,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35925
