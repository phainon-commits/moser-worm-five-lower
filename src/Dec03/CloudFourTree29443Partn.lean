import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29443
def cn0 : Cut := ⟨29443,[(0,4716158501352293),(113187804032455044,134410517288540364),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨6020156033294856,[2, 5, 12, 1, 4, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14516377811063114,[2, 8, 5, 12, 1, 9, 4, 0]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13682979422201206,[2, 3, 1, 9, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15247984688225689,[2, 3, 12, 1, 6, 4, 11, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨22590096083143069,[2, 3, 12, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨29443,[(0,4716158501352293),(113187804032455044,134410517288540364),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨6020156033294856,[2, 5, 12, 1, 4, 11, 0]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14516377811063114,[2, 8, 5, 12, 1, 9, 4, 0]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13682979422201206,[2, 3, 1, 9, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15247984688225689,[2, 3, 12, 1, 6, 4, 11, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨22590096083143069,[2, 3, 12, 1, 4, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨29443,[(0,4716158501352293),(113187804032455044,134410517288540364),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨8769353159697925,[2, 5, 12, 1, 4, 11, 0]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21145505684699632,[2, 8, 5, 12, 1, 9, 4, 0]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19931523064609063,[2, 3, 1, 9, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22211212128921314,[2, 3, 12, 1, 6, 4, 11, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨29443,[(0,4716158501352293),(113187804032455044,134410517288540364),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-16318180760227671) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-16318180760227671) splitn1 arean10 arean11
def cn : Cut := ⟨29443,[(0,4716158501352293),(113187804032455044,134410517288540364),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 2 (212227132560853208) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (212227132560853208) splitn arean0 arean1
end FifthStrict.CloudFourTree29443
