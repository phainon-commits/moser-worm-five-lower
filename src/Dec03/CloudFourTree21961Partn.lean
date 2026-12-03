import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21961
def cn0 : Cut := ⟨21961,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8112121438880063,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨11268941647309187,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12757064414856557,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10330543670603784,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18868605618292570,[0, 9, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18832438686865836,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21961,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8112121438880063,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨7535186475550275,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27093247079933085,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨9681625260500334,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨27747535221944241,[0, 7, 10, 1, 3, 5]⟩,(.cut 0 2 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21961,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8112121438880063,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree21961
