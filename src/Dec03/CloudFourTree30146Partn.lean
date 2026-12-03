import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30146
def cn0 : Cut := ⟨30146,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨8284772126543979,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11503407474068663,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨52269414437315292,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨30146,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨6568529311903047,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9120404040817586,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14927185216317557,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨41441475468889744,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨30146,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-8610882487532389) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-8610882487532389) splitn arean0 arean1
end FifthStrict.CloudFourTree30146
