import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree10652
def cn0 : Cut := ⟨10652,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨13363807010766449,[0, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13992651183977249,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13924606117063323,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6219224576369451,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24557305149751461,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨10652,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨13363807010766449,[0, 2, 10, 1, 4, 7]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13992651183977249,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13924606117063323,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6219224576369451,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24557305149751461,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨10652,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree10652
