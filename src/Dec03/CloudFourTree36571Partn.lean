import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36571
def cn0 : Cut := ⟨36571,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨32825302656918280,[0, 9, 6, 2, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨17111895158555446,[0, 6, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨22120396222454209,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨36571,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨32825302656918280,[0, 9, 6, 2, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨17111895158555446,[0, 6, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨22120396222454209,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36571,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-2152720621883098) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-2152720621883098) splitn arean0 arean1
end FifthStrict.CloudFourTree36571
