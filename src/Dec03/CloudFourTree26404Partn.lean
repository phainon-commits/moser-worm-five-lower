import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree26404
def cn0 : Cut := ⟨26404,[(16506554754733027,18864634005409174),(120262041784483484,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-19037877553598949,-14958332363542032),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨15251927823886633,[9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5499762069933245,[9, 8, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25579585371676416,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25726318772431640,[9, 2, 5, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨26404,[(16506554754733027,18864634005409174),(120262041784483484,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-14958332363542032,-10878787173485114),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨16512214880404746,[9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27693260490472564,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27852118667050624,[9, 2, 5, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨26404,[(16506554754733027,18864634005409174),(120262041784483484,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-14958332363542032) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-14958332363542032) splitn arean0 arean1
end FifthStrict.CloudFourTree26404
