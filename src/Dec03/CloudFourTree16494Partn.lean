import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16494
def cn00 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨12028592691552978,[0, 9, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4710534986216587,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1797536130791193,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18931703571087822,[0, 9, 2, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10475156776654442,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24114069881624911,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn0100 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def fn0100 : AnnotatedLeaf := [⟨⟨12028592691552978,[0, 9, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4710534986216587,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1797536130791193,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18931703571087822,[0, 9, 2, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10475156776654442,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24114069881624911,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0100 : CornerProof.Search := .done
theorem checkn0100 : CornerKernel.rawCheck fn0100 tn0100 cn0100.box = true := by decide +kernel
theorem arean0100 : StrictCut cn0100 := physical cn0100 fn0100 tn0100 checkn0100
def cn0101 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def fn0101 : AnnotatedLeaf := [⟨⟨16315047924825214,[0, 9, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6389160064057941,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2438098027964474,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14208036568666127,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32707251452414178,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0101 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done .done))
theorem checkn0101 : CornerKernel.rawCheck fn0101 tn0101 cn0101.box = true := by decide +kernel
theorem arean0101 : StrictCut cn0101 := physical cn0101 fn0101 tn0101 checkn0101
def cn010 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn010 : WormCoverage.split cn010.box 3 (13598483966856391) = some (cn0100.box,cn0101.box) := by decide +kernel
theorem arean010 : StrictCut cn010 :=
  CloudFourSplit.join cn010 cn0100 cn0101 3 (13598483966856391) splitn010 arean0100 arean0101
def cn011 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨12028592691552978,[0, 9, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4710534986216587,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1797536130791193,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18931703571087822,[0, 9, 2, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10475156776654442,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24114069881624911,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn01 : WormCoverage.split cn01.box 2 (7074237752028440) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 2 (7074237752028440) splitn01 arean010 arean011
def cn0 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 1 (127336279536511924) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 1 (127336279536511924) splitn0 arean00 arean01
def cn1 : Cut := ⟨16494,[(16506554754733027,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨12028592691552978,[0, 9, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4710534986216587,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1797536130791193,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18931703571087822,[0, 9, 2, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10475156776654442,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24114069881624911,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨16494,[(16506554754733027,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree16494
