import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14150
def cn0 : Cut := ⟨14150,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨10404018349286061,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6701241241607213,[0, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3389492810483307,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7534524554491443,[0, 9, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22428634110166492,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21599682971893417,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14150,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨1635710483137507,[0, 9, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨16581767799506380,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨45698477724446198,[0, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8062076791302375,[0, 9, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨79561239535473,[0, 9, 2, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14150,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree14150
