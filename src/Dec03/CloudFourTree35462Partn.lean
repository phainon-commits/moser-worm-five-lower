import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35462
def cn0 : Cut := ⟨35462,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-6782099661950558,-4305441243766195),(0,4486746797276906),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨29114699796397144,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3537345674441691,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19085377605700772,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20320170961388328,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35462,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-6782099661950558,-4305441243766195),(0,4486746797276906),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨8236741084600986,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨63820852953326949,[0, 2, 10, 11, 7]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (0,1) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35462,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-6782099661950558,-4305441243766195),(0,4486746797276906),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree35462
