import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23284
def cn0 : Cut := ⟨23284,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨24600359621307648,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨14203252903509248,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨26420231917441536,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨6833749595669504,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨23284,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨25056600721954304,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨13824585496589824,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨33176407819383808,[0, 7, 1, 5, 12]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨23284,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree23284
