import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree34426
def cn0 : Cut := ⟨34426,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨11731532114656512,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨29866875494507776,[12, 0, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21412804390090752,[12, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5940021241422080,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨619509829456384,[2, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2486850967794432,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨34426,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[12, 0, 8, 10, 1, 6]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨34426,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-1076360310941549) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-1076360310941549) splitn arean0 arean1
end FifthStrict.CloudFourTree34426
