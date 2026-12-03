import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32293
def cn0 : Cut := ⟨32293,[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-7624357099653865,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 5, 6, 12, 1, 7, 4, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done)))) .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨32293,[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-7624357099653865,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 2, 12, 1, 7, 8, 10]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32293,[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-7624357099653865,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-4305441243766195) splitn arean0 arean1
end FifthStrict.CloudFourTree32293
