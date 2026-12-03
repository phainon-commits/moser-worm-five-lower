import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35538
def cn00 : Cut := ⟨35538,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨15986857348767891,[7, 1, 3, 4, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨43138256132068683,[0, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨12932480557091360,[0, 7, 1, 3, 5]⟩,.terminal⟩]
def tn00 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨35538,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 1, 3, 5]⟩,.terminal⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35538,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 0 (66026219018932111) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 0 (66026219018932111) splitn0 arean00 arean01
def cn1 : Cut := ⟨35538,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨30167430846885979,[0, 9, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8907738806208786,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32982424384833169,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35538,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree35538
