import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15470
def cn000 : Cut := ⟨15470,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨9077455922408585,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6375300466739775,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨30986916818823525,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12787828840958127,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12166705061866615,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨663386927131306,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn000 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨15470,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨15470,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
theorem splitn00 : WormCoverage.split cn00.box 4 (-6458161865649292) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 4 (-6458161865649292) splitn00 arean000 arean001
def cn01 : Cut := ⟨15470,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨9077455922408585,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6375300466739775,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨30986916818823525,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12787828840958127,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12166705061866615,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨663386927131306,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨15470,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-2152720621883098) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-2152720621883098) splitn0 arean00 arean01
def cn1 : Cut := ⟨15470,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨9077455922408585,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6375300466739775,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨30986916818823525,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12787828840958127,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12166705061866615,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨663386927131306,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15470,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,14148475504056880),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree15470
