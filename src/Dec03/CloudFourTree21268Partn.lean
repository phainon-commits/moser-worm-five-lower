import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21268
def cn0 : Cut := ⟨21268,[(56593902016227524,58951981266903670),(198078657056796327,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨4263885336790259,[0, 7, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8243910518733473,[0, 7, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨49331570693845564,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10218227488558638,[2, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21268,[(56593902016227524,58951981266903670),(198078657056796327,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4263885336790259,[0, 7, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8243910518733473,[0, 7, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨49331570693845564,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10218227488558638,[2, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21268,[(56593902016227524,58951981266903670),(198078657056796327,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-4305441243766195) splitn arean0 arean1
end FifthStrict.CloudFourTree21268
