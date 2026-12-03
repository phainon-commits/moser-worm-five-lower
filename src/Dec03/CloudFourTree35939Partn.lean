import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35939
def cn : Cut := ⟨35939,[(61310060517579817,61899580330248853),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7479166181771014),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨13625709055266177,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨11358968675917917,[0, 7, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16468240483638872,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨18235261448334102,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨12369414374770865,[8, 1, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35939
