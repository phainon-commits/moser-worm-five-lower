import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree34275
def cn : Cut := ⟨34275,[(58657221360569151,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨31883211955329844,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40174382082598091,[0, 9, 2, 5, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree34275
