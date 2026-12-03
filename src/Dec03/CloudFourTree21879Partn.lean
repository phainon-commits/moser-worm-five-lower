import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21879
def cn00 : Cut := ⟨21879,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨21879,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨7094120861580208,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24652106138080392,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10573220965186974,[4, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨23848257775899903,[5, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5889888297180457,[0, 7, 1, 4, 12]⟩,.terminal⟩]
def tn01 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨21879,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-2719696793371279) splitn0 arean00 arean01
def cn1 : Cut := ⟨21879,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21879,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree21879
