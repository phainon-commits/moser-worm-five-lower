import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree11157
def cn : Cut := ⟨11157,[(14148475504056880,16506554754733027),(159170349420639905,160054629139643460),(3537118876014220,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1189867347099935,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def fn : AnnotatedLeaf := [⟨⟨34280691312523081,[0, 2, 3, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37776902725404854,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree11157
