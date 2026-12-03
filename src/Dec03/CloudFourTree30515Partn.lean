import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30515
def cn : Cut := ⟨30515,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨28318365175017705,[0, 9, 2, 5, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15303963860418881,[0, 8, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨12485689661754040,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15949575340737308,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree30515
