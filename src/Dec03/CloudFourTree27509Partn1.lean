import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27509
def cn10 : Cut := ⟨27509,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨1077541984503718,[0, 9, 2, 5, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13886037519913342,[0, 9, 2, 5, 1, 3, 7, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19441280772276898,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19099658240617251,[0, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18553075520616725,[0, 9, 2, 5, 11, 7]⟩,(.rotate 5 .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨27509,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨2004764525507854,[0, 9, 2, 5, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35534872738855293,[0, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34517956773564787,[0, 9, 2, 5, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨27509,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 0 (66026219018932111) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 0 (66026219018932111) splitn1 arean10 arean11
end FifthStrict.CloudFourTree27509
