import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32094
def cn : Cut := ⟨32094,[(56593902016227524,66026219018932111),(0,14148475504056880),(0,7074237752028440),(-16318180760227671,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨15168632981691510,[9, 5, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13774652237048888,[9, 5, 2, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13037802696178594,[9, 5, 2, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30076506123008942,[0, 5, 2, 6, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree32094
