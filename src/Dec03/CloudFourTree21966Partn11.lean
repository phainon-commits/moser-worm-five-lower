import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21966
def cn11 : Cut := ⟨21966,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 1, 3, 7]⟩,.terminal⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
end FifthStrict.CloudFourTree21966
