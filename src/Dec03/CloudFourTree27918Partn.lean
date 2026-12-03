import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27918
def cn : Cut := ⟨27918,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨11276839355888059,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨18884420018072735,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23105809154482040,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 3 6 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨18790525509485100,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree27918
