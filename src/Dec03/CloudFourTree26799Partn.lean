import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree26799
def cn : Cut := ⟨26799,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree26799
