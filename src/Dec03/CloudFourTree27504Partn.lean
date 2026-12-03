import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27504
def cn : Cut := ⟨27504,[(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨18140613118420668,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9571055695359754,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1533050802019481,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20956658104294455,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21856216317833575,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree27504
