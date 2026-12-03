import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29628
def cn11 : Cut := ⟨29628,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨33262441564358844,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38795152473569091,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
end FifthStrict.CloudFourTree29628
