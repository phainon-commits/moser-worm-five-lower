import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree34909
def cn : Cut := ⟨34909,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree34909
