import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17438
def cn : Cut := ⟨17438,[(56593902016227524,58951981266903670),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨221988306925127,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39182670357275833,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨32652935373726975,[0, 2, 1, 11, 4]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree17438
