import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree26349
def cn0 : Cut := ⟨26349,[(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨26349,[(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨17746299439837400,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1326048521194253,[2, 8, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13645203012354040,[2, 5, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16975652478801015,[9, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22364390585741225,[2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨26349,[(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-19037877553598949) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-19037877553598949) splitn arean0 arean1
end FifthStrict.CloudFourTree26349
